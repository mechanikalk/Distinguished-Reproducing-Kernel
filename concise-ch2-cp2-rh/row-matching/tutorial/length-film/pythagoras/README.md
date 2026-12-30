# From the table to Pythagoras

[Watch the 12 min 48 s film](From%20the%20table%20to%20Pythagoras.mp4) · [English captions](From%20the%20table%20to%20Pythagoras.srt) · [Teaching script](../../squared-length.md) · [Worked proof](../../pythagorean.md)

Walk half a unit to the right. Then turn through a right angle and walk half a unit up. Which part of the picture measures 0.5?

| What we measure | Result |
| --- | --- |
| The walk around the corner | 1 unit |
| The direct segment OC | √0.5 ≈ 0.707 units |
| The square on that segment | **OC² = 0.5 square units** |

The film measures the square on OC directly from matching entries. Then it asks why the two smaller squares add up to it. Going straight instead gives a way to check what depends on the right angle.

## Find a scene

| Start | What changes on screen |
| --- | --- |
| 0:00 | A and O give the same answer on the diagonal. Column B separates them. |
| 0:38 | A borrows E’s row, then B’s. |
| 1:11 | Match a dot to the unit row to read a number. |
| 2:01 | The halfway point appears twice in the comparison. |
| 2:20 | Walk the two legs, draw the shortcut, then build a square on it. The three measurements appear together at 3:39. |
| 3:41 | Compare a turn with going straight. |
| 4:50 | Cover a column. Which movement becomes invisible? |
| 6:11 | Move two points together. Watch the two quarter readings arrive in row C. |
| 7:30 | Try adding yes and no answers. Find where rows C and E agree. At 9:05 follow A + Y to D + D, then to P + P. |
| 10:05 | Stretch the legs and find a new shared test. N denotes squared length. |
| 11:32 | Build three exterior squares and derive a² + b² = c². Try 3 and 4 at 12:10, then return to the half-steps at 12:24. |

## Assumptions

The tables in view are small windows. The argument assumes the [two returns and a positive entry](../../../../polarization/RHPolarSelection.lean#L46). Matching across all allowed tables uses the return results. Checking a few drawings alone would leave this unproved. The triangles use the real plane in the illustrated model. The diagonal measures squared length from O in that plane. Hyperbolic distance inside the disk is a different measurement.

The first 2 minutes 20 seconds retain the [original opening](../README.md). The synthetic narration condenses the classroom script. The optional discussion of blank rows stays in the [written lesson](../../squared-length.md). The [timeline](timeline.json) records the spoken version and caption timings.

## Editing

The MP4 contains selectable captions and chapters. The following commands rebuild the pictures with the released audio from this folder. They use Node with @napi-rs/canvas, Python 3, FFmpeg and ffprobe. The original fonts are Georgia and Avenir Next.

~~~sh
mkdir -p .build
cp timeline.json .build/beats.json
ffmpeg -v error -i 'From the table to Pythagoras.mp4' -map 0:a:0 -ar 48000 -ac 1 .build/voice.wav
node render.cjs
../../movie_tools/movie encode .build/frames/manifest.json .build/voice.wav recut.mp4 24 \
  --subtitles 'From the table to Pythagoras.srt' --chapters chapters.ffmetadata
~~~

For a contact sheet of the half-step example, run `node preview.cjs 8 9 10 11` and open `.build/check.jpg`. The animation source combines the opening in `../engine.js` with `shortcut.js`, `perpendicular.js`, `addition.js` and `finale.js`.

To edit the voice from the local recordings, run `python3 -B pickups.py` followed by `python3 -B assemble.py`. These steps require the individual recordings in `.build/takes` and the original opening in `../.build/sound.wav`. They write a new soundtrack, timeline and chapter list under `.build` and update the sidecar captions here. Re-render with that timeline and encode using `.build/sound.wav` and `.build/chapters.ffmetadata`.
