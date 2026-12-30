#!/usr/bin/env python3
"""Render script.md with Apple's offline Samantha voice and Python's standard library.

Use python3 narration/build.py on macOS. The output includes one WAV for each
spoken paragraph plus a manifest. Sentence pauses are in each clip. Put the
longer pauses for the visual demonstrations between clips when editing.
"""
from __future__ import annotations

from array import array
from concurrent.futures import ThreadPoolExecutor
import json
import math
from pathlib import Path
import re
import subprocess
import tempfile
import wave

HERE = Path(__file__).resolve().parent
SCRIPT = HERE.parent / "script.md"
VOICE = "Samantha"
RATE = 108  # Apple voices interpret this setting differently. See actual WPM below.
SR = 24000

def paragraphs():
    scene = None
    for block in re.split(r"\n\s*\n", SCRIPT.read_text().strip()):
        block = block.strip()
        if block.startswith("## Mathematical notes"):
            break
        title = re.match(r"## (\d+)\.", block)
        if title:
            scene, count = int(title[1])-1, 0
            continue
        if scene is None or block.startswith(("|", "#", "---")) or re.match(r"^\*(?!\*)", block):
            continue
        count += 1
        key = f"{scene}.{count:02d}"
        text = " ".join(block.replace("**", "").split())
        yield dict(id=key, scene=scene, text=text, spoken=pronounce(key, text), file=key+".wav")

def pronounce(key, text):
    # Preserve the articles in "A row", "A filled circle", and so on.
    # For this voice, 'Ay' rhymes with 'eye', while 'Eh' rhymes with 'day'.
    line = re.sub(r"\bA\b(?! (?:row\b|filled circle\b|yes needs\b|single different\b))", "Eh", text)
    line = line.replace("ActiveLink", "Active Link").replace("ReadThrough", "Read Through")
    line = line.replace("Q's", "cue's").replace("“", "").replace("”", "")
    line = line.replace("(x,Eh)", "ex Eh,").replace("(x,C)", "ex C,").replace("(d,O)", "dee oh")
    line = re.sub(r"\bO\b", "Oh", line)
    line = re.sub(r"\bx\b", "ex", line)
    line = re.sub(r"(?<![\w'])t\b", "tee", line)
    # Without the space, speech treats the letter and stop as an initial.
    line = re.sub(r"\b([BCRQ])\.", r"\1 .", line)
    if key == "1.02":
        line = line.replace("with Eh.", "with Eh?")
    if key == "3.04":
        line = line.replace("reads yes", "reads, yes")
    if key == "6.07":
        line = line.replace("Now to rebuild", "Now, to rebuild")
    if key == "9.04":
        line = line.replace("So read", "So, read")
    return line

def db(v):
    return 20 * math.log10(max(1, v)/32768)

def polish(data, key):
    # Trim only the first and last quiet portions. Opening consonants have
    # a 60 ms buffer, with a further 95 ms after the last audible sound.
    hop = SR // 200
    peak = max(map(abs, data))
    gate = max(12, peak * .0012)
    first = next(i for i, v in enumerate(data) if abs(v) >= gate)
    last = next(i for i, v in enumerate(reversed(data)) if abs(v) >= gate)
    samples = array("h", [0] * int(.060*SR)) + data[first:len(data)-last] + array("h", [0] * int(.095*SR))

    # Leave short phoneme gaps alone. Lengthen the silence between thoughts
    # for the listener to compare cells. Give extra room to the yes/no lists.
    quiet = None
    intervals, powers = [], []
    for start in range(0, len(samples)-hop+1, hop):
        block = samples[start:start+hop]
        energy = sum(v*v for v in block) / hop
        powers.append(energy)
        if max(map(abs, block)) < 42:
            if quiet is None:
                quiet = start
        elif quiet is not None:
            if start-quiet >= int(.165*SR):
                intervals.append((start+quiet)//2)
            quiet = None
    extra = .24 if key in {"1.02", "3.04", "4.03", "5.08"} else .17
    for i in reversed(intervals):
        samples[i:i] = array("h", [0] * round(extra*SR))

    # Gate silence out of the level estimate. Aim for -20 dBFS on active
    # speech. Reserve 1.8 dB of headroom for transcoding.
    selected = [power for power in powers if power > max(powers)*.001]
    rms = math.sqrt(sum(selected) / len(selected))
    gain = min(32768*10**(-20/20)/rms, 32768*10**(-1.8/20)/peak)
    return array("h", (round(v*gain) for v in samples)), db(gain*rms)

def render(job):
    row, temp = job
    f = temp / row["file"]
    subprocess.run(["/usr/bin/say", "-v", VOICE, "-r", str(RATE), "-o", str(f),
                    "--data-format=LEI16@24000", row["spoken"]], check=True)
    with wave.open(str(f), "rb") as w:
        assert w.getnchannels()==1 and w.getframerate()==SR and w.getsampwidth()==2
        assert w.getnframes() > SR//8, "Check access to macOS speech services."
        data = array("h", w.readframes(w.getnframes()))
    samples, level = polish(data, row["id"])
    with wave.open(str(f), "wb") as w:
        w.setparams((1, 2, SR, 0, "NONE", "not compressed"))
        w.writeframes(samples.tobytes())
    row["duration"] = round(len(samples)/SR, 6)
    return row, level

def main():
    rows = list(paragraphs())
    with tempfile.TemporaryDirectory(dir=HERE) as tmp:
        folder = Path(tmp)
        with ThreadPoolExecutor(max_workers=3) as pool:
            finished = list(pool.map(render, [(row, folder) for row in rows]))
        levels = [level for _,level in finished]
        output = [row for row,_ in finished]
        for row in output:
            (folder/row["file"]).replace(HERE/row["file"])
        (folder/"manifest.json").write_text(json.dumps(output, ensure_ascii=False, indent=2)+"\n")
        (folder/"manifest.json").replace(HERE/"manifest.json")
    print(f"Rendered {len(rows)} paragraphs, speech RMS {min(levels):.1f} to {max(levels):.1f} dBFS")
    for scene in [*sorted(set(row['scene'] for row in rows)), None]:
        clips = [r for r in output if scene is None or r["scene"]==scene]
        duration = sum(r["duration"] for r in clips)
        words = sum(len(r["text"].split()) for r in clips)
        print(f"{scene if scene is not None else 'All'}  {duration:.2f}s  {words} words  {60*words/duration:.1f} wpm")

if __name__ == "__main__":
    main()
