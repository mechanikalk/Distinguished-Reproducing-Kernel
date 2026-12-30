from pathlib import Path
import json
beats=json.loads(Path('.build/beats.json').read_text())
engine=Path('source/engine.js').read_text()
page=Path('source/player.html').read_text()
assert len(beats)==105 and page.count('/*__ENGINE__*/')==page.count('/*__BEATS__*/[]')==1
page=page.replace('/*__ENGINE__*/',engine).replace('/*__BEATS__*/[]',json.dumps(beats,ensure_ascii=False).replace('</','<\\/'))
Path('Where do the rules of logic come from.html').write_text(page)

chapters=[b for b in beats if b['id'].endswith('.01')]
assert len(chapters)==10
ms=lambda t: str(round(1000*t))
end=beats[-1]['start']+beats[-1]['duration']
metadata=[';FFMETADATA1','title=Where do the rules of logic come from?']
for b,n in zip(chapters,chapters[1:]+[{'start':end}]):
    metadata+=['[CHAPTER]','TIMEBASE=1/1000','START='+ms(b['start']),'END='+ms(n['start']),'title='+b['title']]
Path('.build/chapters.ffmetadata').write_text(chr(10).join(metadata)+chr(10))
