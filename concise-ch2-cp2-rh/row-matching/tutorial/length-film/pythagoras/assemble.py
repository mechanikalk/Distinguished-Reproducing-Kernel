"""Assemble the narration for From the table to Pythagoras, with no changes to source takes.

python3 assemble.py           Build all beats, captions, master audio and chapters.
python3 assemble.py --partial Preview available takes in .build/partial only.

In edits.json, each numeric string maps to optional file, start, end, text,
lead, tail, gain_db, cuts and cues. All source positions refer to the original
recording. A manual cue is [start, end, text] in seconds. Cuts are a list
of [start, end] pairs inside quiet intervals, with a 6ms fade at the join.
"""
import argparse
import array
import itertools
import json
import math
import operator
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import wave


BASE = Path(__file__).resolve().parent
BUILD = BASE / ".build"
FFDIR = Path("/Applications/Descript.app/Contents/Resources/"
             "app.asar.unpacked/node_modules/beamcoder/build/Release")
HZ, FPS = 48000, 24
FRAME = HZ // FPS
BLOCK = HZ // 100
TITLE = "From the table to Pythagoras"
CHAPTERS = {
    0: "Two identical answers", 2: "Borrow a row",
    4: "Read the unit scale", 7: "Where the square comes from",
    8: "What does the half measure?", 12: "Two equal steps",
    16: "How a table recognises a right angle",20: "Move both points together",
    24: "Adding the readings",32: "Unequal legs",36: "Pythagoras"
}

def binary(name):
    return os.getenv(name.upper()) or shutil.which(name) or str(FFDIR / name)


def decode(path):
    """Downmix before measuring levels. Keep sample positions in 48 kHz time."""
    data = array.array("h")
    data.frombytes(subprocess.check_output([
        binary("ffmpeg"), "-nostdin", "-v", "error", "-xerror", "-i", str(path),
        "-map", "0:a:0", "-ar", str(HZ), "-ac", "1", "-f", "s16le", "-",
    ]))
    if sys.byteorder == "big":
        data.byteswap()
    return data


def block_levels(samples):
    levels = []
    for i in range(0, len(samples), BLOCK):
        b = samples[i:i+BLOCK]
        levels.append(math.sqrt(sum(map(operator.mul, b, b)) / len(b)))
    return levels


def remove_pauses(samples, edit):
    """Remove editor-selected spans. Map source cues to the resulting clock."""
    cuts = sorted((round(a*HZ), round(b*HZ)) for a, b in edit.get("cuts", []))
    previous = 0
    n = round(.006*HZ)
    for a, b in cuts:
        if not previous+2*n <= a < b < len(samples)-n:
            raise ValueError("Cuts must be disjoint and within the source.")
        previous = b
    def map_time(t):
        pos = round(t*HZ)
        return (pos - sum(max(0, min(pos, b)-a) for a, b in cuts)) / HZ
    for a, b in reversed(cuts):
        for i in range(n):
            w = (1 - math.cos(math.pi*i/n)) / 2
            samples[a-i-1] = round(samples[a-i-1]*w)
            samples[b+i] = round(samples[b+i]*w)
        del samples[a:b]
    adj = edit.copy()
    for k in ("start", "end"):
        if k in edit:
            adj[k] = map_time(edit[k])
    if "cues" in edit:
        adj["cues"] = [(map_time(a), map_time(b), s) for a,b,s in edit["cues"]]
    return adj


def prepare(samples, index, edit, last):
    start = round(edit.get("start", 0) * HZ)
    end = min(len(samples), round(edit.get("end", len(samples) / HZ) * HZ))
    if not 0 <= start < end:
        raise ValueError(f"Check trim for take {index}")
    levels = block_levels(samples[start:end])
    high = sorted(levels)[int(.93 * len(levels))]
    if high < 4:
        raise ValueError(f"Take {index} appears silent")
    # The source takes have a faint attack at sample zero. Locate strong voice
    # frames, then retain the surrounding audio for the full lead and tail.
    active = [i for i, level in enumerate(levels) if level >= max(3, high * .085)]
    first, stop = start + active[0] * BLOCK, min(end, start + (active[-1]+1)*BLOCK)
    # Keep the quiet consonants and breath on either side of the detected speech.
    lead = round(edit.get("lead", .55 if index == 0 else .31) * HZ)
    tail = round(edit.get("tail", 1.0 if last else .38) * HZ)
    if min(lead, tail) < 0:
        raise ValueError("Use nonnegative lead and tail times")
    frames = math.ceil((stop - first + lead + tail) / FRAME)
    origin = first - lead
    lo, hi = max(start, origin), min(end, origin + frames*FRAME)
    data = samples[lo:hi]
    rms = [v for v in levels if v > high * .10]
    voice = math.sqrt(sum(v*v for v in rms) / len(rms))
    gain = min(32768 * 10**((-19.0 + edit.get("gain_db", 0))/20) / voice,
               32768 * 10**(-2/20) / max(max(data), -min(data)))
    n = min(round(.012*HZ), len(data)//2)
    for i in range(n):
        w = (1 - math.cos(math.pi*i/n)) / 2
        data[i] = round(data[i] * w)
        data[-1-i] = round(data[-1-i] * w)
    result = array.array("h", [0]) * (frames*FRAME)
    result[lo-origin:hi-origin] = array.array("h", (round(gain*v) for v in data))
    return result, origin/HZ, lead/HZ, (stop-origin)/HZ, 20*math.log10(gain)


def split_cost(words, i):
    """Lower cost at clause boundaries, higher between articles and nouns."""
    before, after = words[i-1], words[i].lower()
    if before.endswith((",", ".", "?", "!")):
        return -2
    if before.lower() in ("a", "an", "the", "one", "to", "of", "in", "our", "that"):
        return 3
    if after in ("and", "but", "when", "that", "if", "at", "as", "from", "in", "on"):
        return -1
    return 0


def divide(sentence, max_len, max_words):
    words = sentence.split()
    if len(sentence) <= max_len and len(words) <= max_words:
        return [sentence]
    i = min(range(1, len(words)), key=lambda n: abs(n-len(words)/2)
            + split_cost(words, n) + abs(len(" ".join(words[:n]))-len(sentence)/2)/6)
    return divide(" ".join(words[:i]), max_len, max_words) + divide(
        " ".join(words[i:]), max_len, max_words)


def phrases(transcript):
    lines = []
    for sentence in re.split(r"(?<=[.?!])\s+", transcript.strip()):
        lines.extend(divide(sentence, 68, 13))
    return lines


def wrap(phrase):
    if len(phrase) <= 40:
        return phrase
    words = phrase.split()
    pairs = [(" ".join(words[:i]), " ".join(words[i:]), split_cost(words, i))
             for i in range(1, len(words))]
    a, b, _ = min(pairs, key=lambda p: abs(len(p[0])-len(p[1])) / 6 + p[2]
                  + 8 * max(0, len(p[0])-40, len(p[1])-40))
    return a + "\n" + b


def align(samples, transcript, begin, stop):
    """Fit clause breaks to pauses with cumulative and local timing costs."""
    if not transcript.strip():
        return []
    lines = phrases(transcript)
    db = block_levels(samples)
    threshold = sorted(db)[int(.90*len(db))] * .065
    lo, hi = round(100*begin), round(100*stop)
    speech = [min(1, v/threshold) for v in db]
    clock = list(itertools.accumulate((.08+.92*v for v in speech), initial=0))
    # Value is the length in hundredths of a second of the surrounding pause.
    candidates = dict.fromkeys(range(lo+25, hi-24, 5), 0)
    i = lo
    while i < hi:
        if db[i] >= threshold:
            i += 1
            continue
        j = i + 1
        while j < hi and db[j] < threshold:
            j += 1
        if j-i >= 6:
            candidates[(i+j)//2] = j-i
        i = j
    weights = [sum(.7+len(w)**.7 for w in s.split()) for s in lines]
    scale = (clock[hi]-clock[lo]) / sum(weights)
    # Long pauses get a strong preference at full stops. A low-energy gap
    # inside one sentence can still be closer to the predicted word count.
    dp = {lo: (0., [])}
    for k, (line, weight) in enumerate(zip(lines, weights)):
        target = clock[lo] + scale * sum(weights[:k+1])
        final = k == len(lines)-1
        options = [hi] if final else [t for t in candidates if abs(clock[t]-target) < 280]
        following = {}
        for t in options:
            pause = candidates.get(t, 0)
            cost = ((clock[t]-target)/100)**2
            if not final:
                strong = line.endswith((".", "?", "!"))
                cost += (2.7 if strong else .75) * math.exp(-pause/(23 if strong else 9))
            best = math.inf
            for previous, (base, path) in dp.items():
                if t - previous < 31:
                    continue
                spoken = clock[t] - clock[previous]
                err = (spoken-scale*weight) / (23 + .22*weight*scale)
                score = base + err**2 + cost
                if score < best:
                    best, route = score, path + [t]
            if math.isfinite(best):
                following[t] = best, route
        dp = following
    if hi not in dp:
        raise ValueError("Cannot align captions. Check the transcript against the edit.")
    edges = [lo] + dp[hi][1]
    result = []
    for s, a, b in zip(lines, edges, edges[1:]):
        start = max(0, a-8)
        end = b-9 if b < hi else min(len(db), b+16)
        if candidates.get(a, 0) >= 80:
            start = a + candidates[a]//2 - 15
        if candidates.get(b, 0) >= 80:
            end = b - candidates[b]//2 + 28
        result.append({"start": start/100, "end": end/100, "text": s})
    return result


def srt_time(s):
    sec, ms = divmod(round(s*1000), 1000)
    minute, second = divmod(sec, 60)
    return f"{minute//60:02}:{minute%60:02}:{second:02},{ms:03}"


def write_tracks(folder, beats, partial):
    headers = [";FFMETADATA1", f"title={TITLE}", "language=eng"]
    sections = [b for b in beats if b["id"] in CHAPTERS]
    end = beats[-1]["start"] + beats[-1]["duration"]
    for b, t in zip(sections, [s["start"] for s in sections[1:]]+[end]):
        headers.extend(["[CHAPTER]", "TIMEBASE=1/1000", f"START={round(1000*b['start'])}",
                        f"END={round(1000*t)}", "title="+CHAPTERS[b["id"]]])
    (folder/"chapters.ffmetadata").write_text("\n".join(headers)+"\n")
    (folder/"beats.json").write_text(json.dumps(beats, indent=2, ensure_ascii=False)+"\n")
    srt, last = [], 0.
    for beat in beats:
        for c in beat["cues"]:
            a, b = beat["start"]+c["start"], beat["start"]+c["end"]
            if not last <= a < b <= end+.001:
                raise ValueError(f"Overlapping or invalid cue in {beat['id']}, {c}")
            srt.append(f"{len(srt)+1}\n{srt_time(a)} --> {srt_time(b)}\n{wrap(c['text'])}\n")
            last = b
    ((folder if partial else BASE)/(TITLE+".srt")).write_text("\n".join(srt)+"\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--partial", action="store_true")
    args = parser.parse_args()
    out = BUILD/"partial" if args.partial else BUILD
    out.mkdir(parents=True, exist_ok=True)
    source = json.loads((BASE/"spoken.json").read_text())
    assert [s['id'] for s in source] == list(range(8,40))
    original = json.loads((BASE.parent/"timeline.json").read_text())[:8]
    edit_file = BASE/"edits.json"
    edits = json.loads(edit_file.read_text()) if edit_file.exists() else {}
    files = [BASE/edits.get(str(i), {}).get("file", f".build/takes/take{i:02}.wav")
             for i in range(8,8+len(source))]
    missing = [p.name for p in files if not p.is_file()]
    if (not args.partial and missing) or len(missing) == len(files):
        raise SystemExit("Missing takes " + ", ".join(missing))
    frames, beats = sum(b["frames"] for b in original), original
    temp = out/"sound.tmp.wav"
    with wave.open(str(temp), "wb") as dst:
        dst.setparams((1, 2, HZ, 0, "NONE", ""))
        with wave.open(str(BASE.parent/'.build/sound.wav'), 'rb') as src:
            assert src.getframerate()==HZ and src.getnchannels()==1
            dst.writeframesraw(src.readframes(frames*FRAME))
        for index, path in enumerate(files,8):
            if not path.is_file():
                continue
            raw = decode(path)
            edit = remove_pauses(raw, {"lead":0.42, "tail":0.92 if index != 39 else 3.1, **edits.get(str(index), {})})
            text = edit.get("text", source[index-8]["text"])
            samples, origin, first, stop, gain = prepare(
                raw, index, edit, index == 39)
            count = len(samples)//FRAME
            if edit.get("cues"):
                cues = [dict(start=max(0, a-origin), end=min(count/FPS, b-origin), text=s)
                        for a, b, s in edit["cues"]]
            else:
                cues = align(samples, text, first, stop)
            beats.append(dict(id=index, frames=count, start=frames/FPS, duration=count/FPS,
                              text=text, cues=cues, source_offset=origin,
                              cuts=edit.get("cuts", [])))
            if sys.byteorder == "big":
                samples.byteswap()
            dst.writeframesraw(samples.tobytes())
            frames += count
            print(f"{index:02}  {count/FPS:6.2f}s  {gain:+.1f} dB  {len(cues)} cues")
    duration = float(subprocess.check_output([
        binary("ffprobe"), "-v", "error", "-show_entries", "format=duration", "-of",
        "default=noprint_wrappers=1:nokey=1", str(temp)]))
    if abs(duration - frames/FPS) > 1/HZ:
        raise ValueError("Audio length differs from picture timing")
    write_tracks(out, beats, args.partial)
    temp.replace(out/"sound.wav")
    print(f"{len(beats)} takes, {frames} frames, {duration:.3f}s in {out}")


if __name__ == "__main__":
    main()
