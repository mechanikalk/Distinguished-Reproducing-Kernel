"""Compare the delivered animation, caption text and encoded media with the script."""
from pathlib import Path
import subprocess,runpy,json,re
from paragraphs import paragraphs

tool=runpy.run_path("movie_tools/movie")['tool']
file="Where do the rules of logic come from"
movie=Path(file+".mp4")
def output(name,*args):
    return subprocess.check_output([tool(name),'-v','error',*args],text=True)

data=json.loads(output('ffprobe','-show_chapters','-show_streams','-of','json',str(movie)))
chapters=data['chapters']
tracks={s['codec_type']:s for s in data['streams']}
beats=json.loads(Path('.build/beats.json').read_text())
frames=sum(b['frames'] for b in beats)
video=tracks['video']
assert video['width']==1920 and video['height']==1080 and video['avg_frame_rate']=='24/1'
assert int(video['nb_frames'])==frames and tracks['audio']['codec_name']=='aac'
assert all(abs(float(tracks[t]['duration'])-frames/24)<.001 for t in ('audio','video'))
starts=[b for b in beats if b['id'].endswith('.01')]
assert len(starts)==len(chapters)==10
for b,chapter in zip(starts,chapters):
    assert abs(b['start']-float(chapter['start_time']))<.002 and b['title']==chapter['tags']['title']
numbers=list(paragraphs())
assert len(beats)==len(numbers)==105
for b,row in zip(beats,numbers):
    assert all(b[k]==v for k,v in row.items())
def cues(srt):
    return [tuple(p.split('\n')[1:]) for p in srt.strip().split('\n\n')]
subtitle=output('ffmpeg','-i',str(movie),'-map','0:s:0','-f','srt','-')
embedded,standalone=cues(subtitle),cues(Path(file+'.srt').read_text())
assert embedded==standalone and len(embedded)==207
assert ' '.join(' '.join(c[1:]) for c in embedded)==' '.join(b['text'] for b in beats)
html=Path(file+'.html').read_text()
assert Path('source/engine.js').read_text() in html
assert json.loads(re.search(r'const beats=(\[.*\]);\n',html)[1])==beats
print('Checked 10 chapters, 105 animated cues, 207 embedded and external captions and',frames,'frames with matching audio')
