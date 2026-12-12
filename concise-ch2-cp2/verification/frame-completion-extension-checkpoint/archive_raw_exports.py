from pathlib import Path
import gzip,hashlib,json,shutil
D=Path(__file__).resolve().parent;records=[]
for stem in ['predecessor','canonical']:
 p=D/(stem+'-compiled-declarations.json');q=p.with_suffix('.json.gz')
 with p.open('rb') as f:h=hashlib.file_digest(f,'sha256').hexdigest()
 size=p.stat().st_size
 with p.open('rb') as src,gzip.GzipFile(filename=str(q),mode='wb',mtime=0) as dst:shutil.copyfileobj(src,dst)
 with gzip.open(q,'rb') as f:assert hashlib.file_digest(f,'sha256').hexdigest()==h
 with q.open('rb') as f:qh=hashlib.file_digest(f,'sha256').hexdigest()
 records.append({'raw_filename':p.name,'raw_sha256':h,'raw_bytes':size,'archive':q.name,'archive_sha256':qh,'archive_bytes':q.stat().st_size,'records':52,'lossless_hash_verified':True})
 p.unlink()
(D/'raw-export-archives.json').write_text(json.dumps({'status':'verified-lossless','exports':records,'scope':'Two independent52-owned declaration snapshots; complete normalized type/body trees and raw Expr renderings. Unfrozen duplicate uncompressed files removed only after lossless hash verification due disk pressure.'},indent=2)+'\n')
print(json.dumps(records))
