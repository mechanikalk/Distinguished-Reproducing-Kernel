# Where do the rules of logic come from?

[Watch the narrated lesson](Where%20do%20the%20rules%20of%20logic%20come%20from.mp4) · [Present the animation](Where%20do%20the%20rules%20of%20logic%20come%20from.html) · [Read the script](script.md) · [Edit the companion slides](https://chatgpt.com/space/page_58ad2db69b508191a2c032e06e86d41a)

The film runs 11 minutes 53 seconds. It includes ten chapters, optional English captions and synthetic narration by the macOS Samantha voice. The same captions are available as a separate [SRT file](Where%20do%20the%20rules%20of%20logic%20come%20from.srt).

The silent HTML presentation works offline. Open it in a browser and use the arrow keys or Space to move through the 105 cues. Each one animates and waits. Press R to replay the current cue, P for automatic playback, C for captions, H for controls and F for full screen. On a phone, turn it sideways for the three-table comparison. The editable deck has 25 still slides with speaker notes.

| Start | Scene | Editable slides |
|---|---|---|
| 0:00 | The world of relationships and the missing arrow | 1–3 |
| 0:59 | A name you can never recover | 4–6 |
| 1:54 | Evaluation and reproduction | 7 |
| 2:57 | Which rows agree? | 8 |
| 3:41 | The return trip | 9–11 |
| 4:45 | Two ways to get a no | 12–15 |
| 6:19 | The first return rule | 16–17 |
| 7:47 | The missing arrow returns | 18–20 |
| 9:03 | Why the whole row agrees | 21 |
| 9:55 | A second way to read the answer | 22–25 |

The [Lean argument](../RHRowMatching.lean) uses the [entry return requirement](../../polarization/RHPolarSelection.lean#L46) to prove symmetry and agreement of rows sharing a pair. It uses logic throughout. The reason for choosing that particular return requirement remains open. The [mathematical notes](script.md#mathematical-notes-for-review) separate the example, the premise, and the conclusions.

For comparison, the [first cut](Can%20a%20table%20reproduce%20itself.mp4) starts with the hidden letter. Its [animation](Can%20a%20table%20reproduce%20itself.html) and [script](table-first.md) are preserved.

## From the table to Pythagoras

The geometry chapters start with [reconstructing the disk](klein-reconstruction.md), then ask [why the real plane fails the second return](real-plane-return.md). Follow [the quarter-turn](quarter-turn.md) and [the row and column readings](row-column-conjugation.md) to [the squared-length argument](squared-length.md).

[Watch From the table to Pythagoras](length-film/pythagoras/From%20the%20table%20to%20Pythagoras.mp4) · [Chapters and captions](length-film/pythagoras/README.md)

[Revised script through Pythagoras](squared-length.md#5-what-does-the-half-measure) · [Print the eleven scenes](length-film/output/pdf/From%20the%20table%20to%20Pythagoras.pdf) · [Worked proof](pythagorean.md) · [Original film and captions](length-film/README.md)

## Where do numbers come from?

[Proposed five films and opening script](where-numbers-come-from.md) · [Closure and the two returns](where-numbers-come-from.md#a-distinction-for-the-presenter)

## Rebuilding the opening film

Use Python 3.9 or later, Node with @napi-rs/canvas, FFmpeg and ffprobe. The recorded clips in narration/ are sufficient. To regenerate the voice on macOS, run the optional command python3 -B narration/build.py before assembly. Changes to speech timing may need corresponding edits to the caption breaks in source/timing.py and the animation cues in source/engine.js.

~~~sh
python3 -B ../test_rows.py
python3 -B source/timing.py
python3 -B source/assemble.py
node source/render.cjs
movie_tools/movie encode .build/frames/manifest.json .build/sound.wav \
  'Where do the rules of logic come from.mp4' 24 \
  --subtitles 'Where do the rules of logic come from.srt' \
  --chapters .build/chapters.ffmetadata
python3 -B source/verify.py
~~~

The renderer uses zero-based scene numbers in the filenames. It regenerates the temporary frames under .build/. The standalone HTML and the MP4 both use source/engine.js.
