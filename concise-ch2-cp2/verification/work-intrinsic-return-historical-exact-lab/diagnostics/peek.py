import gzip,json,re,collections,csv
from pathlib import Path
base=Path('../work-intrinsic-return-local-squares')
old=json.load(gzip.open(base/'prior/historical-types.json.gz'))['entries']
classes={row['name']:row['class'] for row in csv.DictReader(open(base/'signature-check.tsv'),delimiter='\t')}
def statement(k):
 return ' '.join(re.sub(r'^@?' + re.escape(k) + r'(?:\.\{[^}]*\})?\s*:\s*','',old[k]['statement']).split())
