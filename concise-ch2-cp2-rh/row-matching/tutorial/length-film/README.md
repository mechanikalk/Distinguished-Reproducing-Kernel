# The length of a yes

[Watch From the table to Pythagoras](pythagoras/From%20the%20table%20to%20Pythagoras.mp4) · [Chapters and captions](pythagoras/README.md)

[Read the revised script](../squared-length.md) · [Printable script](output/pdf/From%20the%20table%20to%20Pythagoras.pdf) · [Worked proof](../pythagorean.md)

In [scene 5](../squared-length.md#5-what-does-the-half-measure), the replacement for 2:20 in the original cut, the walk takes 1 unit, the shortcut measures about 0.707 units and its **squared direct length is 0.5 square units**. Scenes 6 through 11 explain why the two squares add. The proof finishes with Pythagoras and the 3-4-5 triangle.

## Original cut

[Watch the original film](The%20length%20of%20a%20yes.mp4) · [English captions](The%20length%20of%20a%20yes.srt)

A point halfway to the rim and the centre of the circle both answer no when asked about themselves. Can we tell them apart after taking away the ruler?

The following timings, soundtrack and animation sources go with the original film. Its final chapter appears as an optional interlude in the revised script.

| Start | What to watch |
|---|---|
| 0:00 | The two diagonal entries agree. Look across the rows. |
| 0:38 | Hold the cell $(A,A)$ fixed as the rows change. |
| 1:26 | In the quadrupling table, the dots at $(A,A)$ and $(E,P)$ light up together. The measurement is a quarter. |
| 2:01 | Move a factor of one half across the comparison. Try the point two perpendicular half-steps away. |
| 2:53 | Follow one yes through a row match and a transpose to see why every nonblank row can light up on the diagonal. |

The film assumes the [two return requirements](../../../polarization/RHPolarSelection.lean#L46). We see small windows into the tables. The theorem about a shared yes is what lets us reason about all admissible tables. The unit G in the final proof is chosen in the direction of X. Earlier, G labels the vertical unit in the specific drawing.

## Editing the film

To regenerate the printable script from the eleven spoken scenes in squared-length.md, run `python3 print_script.py` on macOS with ReportLab, Georgia, Arial and rsvg-convert.

The [timeline](timeline.json) contains the final narration, caption cues and frame counts. The film uses synthetic speech. The original script in narration.json precedes the audio cuts in edits.json. The file assemble.py rebuilds the timeline from the local isolated takes under .build/takes. To edit the animation with the finished soundtrack, use the following commands from this folder. They require Node with @napi-rs/canvas, Python 3, FFmpeg and ffprobe. The original typography uses Georgia and Avenir Next.

~~~sh
mkdir -p .build
cp timeline.json .build/beats.json
ffmpeg -v error -i 'The length of a yes.mp4' -map 0:a:0 -ar 48000 -ac 1 .build/voice.wav
node render.cjs
../movie_tools/movie encode .build/frames/manifest.json .build/voice.wav length-recut.mp4 24 \
  --subtitles 'The length of a yes.srt' --chapters chapters.ffmetadata
~~~

To check selected scenes before rendering, run `node preview.cjs 3 4 6` and open `.build/check.jpg`. Scene numbers start at zero.
