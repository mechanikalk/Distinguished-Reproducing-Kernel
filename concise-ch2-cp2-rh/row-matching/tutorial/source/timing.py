#!/usr/bin/env python3
"""From the tutorial directory, run python3 source/timing.py after narration/build.py."""

import json
from pathlib import Path
import wave

from paragraphs import paragraphs

FPS = 24
SR = 24000
STEP = SR // FPS
SOURCE = Path("narration")
BUILD = Path(".build")
SRT = Path("Where do the rules of logic come from.srt")

# Leave the viewer time to move the strips or think through a witness.
PUZZLES = {
    "0.01": 1.35, "0.06": 2.25, "0.09": 1.04, "0.10": .85, "1.04": 2.75, "3.05": 2.65, "4.05": 2.85, "5.02": 2.8,
    "4.08": 1.25, "5.11": 1.95, "5.16": 3, "7.06": 2.7, "9.06": 2.75, "9.13": 3,
}


def pause(row, next_scene):
    if row["id"] in PUZZLES:
        return PUZZLES[row["id"]]
    if row["scene"] != next_scene:
        return 1.2
    if row["text"].endswith("?") or row["id"] in {"5.05", "5.15", "7.03", "8.09", "9.12"}:
        return 0.9
    return 0.6 if len(row["text"]) < 60 else 0.75


def assemble():
    rows = list(paragraphs())
    clips = json.loads((SOURCE / "manifest.json").read_text(encoding="utf-8"))
    if len(rows) != len(clips):
        raise ValueError("Render the narration for the current script first")
    BUILD.mkdir(exist_ok=True)
    start = 0
    with wave.open(str(BUILD / "sound.wav"), "wb") as mix:
        mix.setparams((1, 2, SR, 0, "NONE", "not compressed"))
        for i, (row, clip) in enumerate(zip(rows, clips)):
            if any(row[key] != clip[key] for key in ("scene", "id", "text")):
                raise ValueError(f"Narration mismatch at {row['id']}")
            with wave.open(str(SOURCE / clip["file"]), "rb") as wav:
                if wav.getparams()[:3] != (1, 2, SR):
                    raise ValueError(f"Expected 24 kHz mono PCM16 at {row['id']}")
                samples = wav.getnframes()
                data = wav.readframes(samples)
                if not samples or len(data) != 2 * samples:
                    raise ValueError(f"Truncated recording at {row['id']}")
            next_scene = rows[i+1]["scene"] if i+1 < len(rows) else None
            rest = round(pause(row, next_scene) * SR)
            frames = (samples + rest + STEP - 1) // STEP
            row.update(spokenDuration=samples/SR, frames=frames, duration=frames/FPS, start=start/FPS)
            mix.writeframesraw(data)
            mix.writeframesraw(bytes((frames * STEP - samples) * 2))
            start += frames
    (BUILD / "beats.json").write_text(json.dumps(rows, indent=2, ensure_ascii=False)+"\n", encoding="utf-8")
    for row in rows:
        if row["id"].endswith(".01"):
            m, s = divmod(round(row["start"]), 60)
            print(f'{m}:{s:02d}  {row["title"]}')
    print(f"{len(rows)} clips, {start} frames, {start / FPS:.3f} seconds")
    return rows


# Caption entrances measured from the start of each recording. Anchor the
# next words to the gaps in the speech, keeping the letters as written.
# Every paragraph already starts a cue at zero.
CUTS = {
    "0.03": [(3.12, "But all")],
    "0.04": [(2.78, "The letters")],
    "0.05": [(2.48, "A is")],
    "0.07": [(1.98, "I could"), (4.14, "or I")],
    "0.08": [(3.15, "to recover")],
    "0.09": [(3.32, "And it's")],
    "0.10": [(3.45, "and still")],
    "7.11": [(1.70, "We never"), (3.99, "We asked"), (7.95, "and symmetry")],
    "9.11": [(2.11, "What we"), (4.79, "And we")],
    "1.02": [(3.47, "No."), (4.50, "With B"), (6.70, "With C")],
    "1.05": [(1.24, "But slide")],
    "1.06": [(3.55, "as long"), (6.62, "Would it")],
    "1.08": [(3.26, "If all"), (7.02, "A works")],
    "2.01": [(3.50, "We get")],
    "2.02": [(2.78, "Could we"), (5.45, "to produce")],
    "2.04": [(4.28, "So the way")],
    "2.05": [(3.55, "requires"), (6.01, "and gives"), (8.96, "Let's try")],
    "2.06": [(4.55, "But each"), (7.12, "we can compare")],
    "3.01": [(1.84, "A filled"), (6.09, "Compare A")],
    "3.04": [(2.97, "yes, no")],
    "3.07": [(2.32, "We asked"), (6.45, "that the original")],
    "4.02": [(4.06, "Bring that")],
    "4.05": [(2.42, "Which name")],
    "4.06": [(2.58, "Could that")],
    "4.07": [(3.14, "So even"), (6.13, "Either name")],
    "4.09": [(3.40, "We asked"), (6.90, "that says")],
    "5.01": [(3.30, "Its row"), (6.50, "Every answer")],
    "5.03": [(2.61, "Absolutely.")],
    "5.06": [(3.39, "Look down")],
    "5.07": [(3.95, "what do")],
    "5.08": [(3.42, "No."), (4.44, "At B"), (6.45, "At C"), (8.56, "At O")],
    "5.13": [(2.87, "asked it")],
    "5.16": [(3.85, "Could it")],
    "6.02": [(4.68, "What has")],
    "6.03": [(3.60, "The first")],
    "6.04": [(3.89, "The rule")],
    "6.05": [(3.16, "It checks"), (8.12, "Agreement works")],
    "6.06": [(3.91, "where O"), (6.03, "If (x,C)"), (9.68, "we'll say")],
    "6.07": [(3.32, "can we")],
    "6.08": [(2.18, "And in Q")],
    "6.09": [(2.39, "We get"), (5.48, "And C")],
    "6.10": [(2.64, "Every original"), (5.38, "and every")],
    "7.01": [(2.10, "the rule")],
    "7.02": [(4.34, "So when"), (7.55, "B has")],
    "7.04": [(2.60, "Does B")],
    "7.08": [(3.97, "That's the")],
    "7.09": [(3.87, "Exactness means")],
    "7.10": [(4.33, "The table"), (6.38, "The argument")],
    "8.03": [(3.14, "By symmetry")],
    "8.07": [(1.80, "and the same")],
    "8.08": [(3.12, "We can put")],
    "8.10": [(2.48, "A single")],
    "9.01": [(1.55, "Could we")],
    "9.02": [(2.16, "No, yes"), (4.88, "It's a copy")],
    "9.03": [(2.74, "When we"), (5.54, "we recover"), (8.05, "And copying")],
    "9.04": [(2.64, "The right-hand"), (6.87, "So read")],
    "9.06": [(2.92, "The column"), (6.15, "Where do")],
    "9.07": [(2.21, "The mirror"), (4.46, "You can")],
    "9.08": [(3.19, "On these"), (6.35, "and every row"), (9.19, "So both")],
    "9.09": [(1.42, "those two"), (3.81, "of the operation")],
    "9.10": [(2.16, "but we"), (4.71, "Later,"), (7.59, "and had")],
    "9.12": [(3.82, "We began"), (7.73, "That leaves")],
    "9.13": [(2.50, "through a pair")],
}


# Keep table entries together. In particular, a name should stay next
# to its comparison, so "A against B" never wraps between A and B.
BREAK_BEFORE = (
    "gets the same answer", "to reproduce itself", "the two rows in Q",
    "and got back a pattern", "already knows by name", "of the agreement table",
    "the other three places", "any of our first three", "So did its match",
    "for that one answer", "asks us to look", "for a chain of names",
    "by matching a column", "doesn't change its answer", "B against B",
    "“same views.”", "every column on the right", "has a match in Q",
    "forces two rows", "your finger on row",
)


def wrap(text):
    if len(text) <= 42:
        return text
    options = []
    for i, c in enumerate(text):
        if c != " ":
            continue
        a, b = text[:i], text[i+1:]
        if max(len(a), len(b)) > 42:
            continue
        if b.startswith(BREAK_BEFORE):
            return a+"\n"+b
        score = abs(len(a) - len(b))
        if a.endswith((".", "?", ",")):
            score -= 23
        if a.split()[-1].lower() in "a an the to of it that in by with at".split():
            score += 15
        if b.split()[0].lower() in "and or but for in when as at with to that".split():
            score -= 9
        options.append((score, a+"\n"+b))
    if not options:
        raise ValueError(f"Add a cue break to {text!r}")
    return min(options)[1]


def stamp(time):
    minutes, ms = divmod(round(time * 1000), 60000)
    hours, minutes = divmod(minutes, 60)
    seconds, ms = divmod(ms, 1000)
    return f"{hours:02d}:{minutes:02d}:{seconds:02d},{ms:03d}"


def cues(rows):
    for row in rows:
        text = row["text"]
        pos, begin = 0, 0
        for end, anchor in CUTS.get(row["id"], []):
            cut = text.index(" " + anchor, pos) + 1
            yield row["id"], row["start"] + begin, row["start"] + end, wrap(text[pos:cut].strip())
            pos, begin = cut, end
        end = row["spokenDuration"] + min(.5, row["duration"] - row["spokenDuration"] - .15)
        yield row["id"], row["start"] + begin, row["start"] + end, wrap(text[pos:])


def subtitles(rows):
    entries = []
    for i, (key, begin, end, text) in enumerate(cues(rows), 1):
        if end <= begin:
            raise ValueError(f"Check the caption times for {key}")
        entries.append(f"{i}\n{stamp(begin)} --> {stamp(end)}\n{text}\n")
    SRT.write_text("\n".join(entries), encoding="utf-8")
    print(f"{len(entries)} captions")


if __name__ == "__main__":
    subtitles(assemble())
