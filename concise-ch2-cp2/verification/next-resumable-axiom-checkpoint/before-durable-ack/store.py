"""Durable records for the unapplied resumable public-axiom prototype."""
from pathlib import Path
import hashlib
import json
import os
import tempfile

PREFIX = 'RESUMABLE_AXIOM '
FIELDS = {'kind','binding_sha256','name','builtin_axioms','memoized_axioms','equal'}

def encoded(value):
    return json.dumps(value,sort_keys=True,separators=(',',':'),ensure_ascii=False).encode()

def object_sha(value):
    return hashlib.sha256(encoded(value)).hexdigest()

def file_sha(path):
    h = hashlib.sha256()
    with Path(path).open('rb') as f:
        for block in iter(lambda:f.read(1024*1024),b''):
            h.update(block)
    return h.hexdigest()

def need(value,message):
    if not value:
        raise ValueError(message)

def load(path):
    return json.loads(Path(path).read_text())

def sync_dir(path):
    fd = os.open(path,os.O_RDONLY)
    try: os.fsync(fd)
    finally: os.close(fd)

def atomic_json(path,value):
    path = Path(path)
    path.parent.mkdir(parents=True,exist_ok=True)
    fd,tmp = tempfile.mkstemp(prefix='.pending-',dir=path.parent)
    try:
        with os.fdopen(fd,'wb') as f:
            f.write(encoded(value)+b'\n');f.flush();os.fsync(f.fileno())
        os.replace(tmp,path)
        sync_dir(path.parent)
    finally:
        if Path(tmp).exists(): Path(tmp).unlink()

def validate_plan(plan):
    need(plan['schema']==1,'Unsupported plan schema')
    binding = plan['binding']
    need(plan['binding_sha256']==object_sha(binding),'Binding digest differs')
    names=binding['expected_inventory'];selected=binding['selected_names']
    need(names and len(names)==len(set(names)) and names==sorted(names),'Bad full inventory')
    need(selected and len(selected)==len(set(selected)) and set(selected)<=set(names),'Bad selected inventory')
    if binding['scope']=='full-public-theorem-sweep':
        need(selected==names,'Full plan narrowed theorem coverage')
    else:
        need(binding['scope']=='partial-prototype-sample','Unknown audit scope')
    for item in binding['files']:
        p=Path(item['path'])
        need(str(p.resolve())==item['resolved_path'] and p.is_file() and file_sha(p)==item['sha256'],
             'Pinned input drift: '+str(p))
    return binding

def validate_record(payload,plan):
    b=plan['binding']
    need(set(payload)==FIELDS and payload['kind']=='theorem','Invalid record schema')
    need(payload['binding_sha256']==plan['binding_sha256'],'Record from another binding')
    need(payload['name'] in b['selected_names'],'Unknown completed theorem')
    x,y=payload['builtin_axioms'],payload['memoized_axioms']
    need(isinstance(x,list) and all(isinstance(n,str) for n in x) and len(x)==len(set(x)),
         'Malformed or duplicate axiom result')
    need(payload['equal'] is True and x==y,'Built-in/memo disagreement')
    need(set(x)<=set(b['allowed_axioms']),'Unexpected axiom')
    need(not payload['name'].startswith(tuple(b['core_prefixes'])) or not x,'Core axiom dependency')
    return payload

def record_filename(name):
    return hashlib.sha256(name.encode()).hexdigest()+'.json'

def read_records(directory,plan):
    result={}
    directory=Path(directory)
    if not directory.exists(): return result
    for p in directory.iterdir():
        if p.name.startswith('.pending-'):
            continue  # interrupted atomic writes are never accepted as completed records
        need(p.is_file() and not p.is_symlink() and p.suffix=='.json','Unexpected record path')
        wrapper=load(p)
        need(set(wrapper)=={'record','record_sha256'},'Bad record wrapper')
        payload=validate_record(wrapper['record'],plan)
        need(wrapper['record_sha256']==object_sha(payload),'Corrupt record checksum')
        need(p.name==record_filename(payload['name']),'Record filename/name mismatch')
        need(payload['name'] not in result,'Duplicate completed name')
        result[payload['name']]=payload
    return result

def save_record(directory,payload,plan):
    validate_record(payload,plan)
    path=Path(directory)/record_filename(payload['name'])
    need(not path.exists(),'Refusing duplicate record overwrite')
    atomic_json(path,{'record':payload,'record_sha256':object_sha(payload)})
