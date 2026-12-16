"""Reject corrupt/unbound cache state; fixtures are never theorem audit evidence."""
from copy import deepcopy
from pathlib import Path
import tempfile
from store import *

D=Path(__file__).resolve().parent

def main():
    plan=load(D/'sample-plan.json')
    actual=read_records(D/'sample-state/records',plan)
    need(actual,'Need a real worker-produced record before corruption tests')
    original=next(iter(actual.values()))
    cases=[]
    def reject(label,action):
        try: action()
        except (ValueError,KeyError,TypeError,__import__('json').JSONDecodeError):
            cases.append({'case':label,'rejected':True});return
        raise AssertionError('Accepted invalid case: '+label)
    for label,mutate in [
        ('wrong binding',lambda x:x.update(binding_sha256='0'*64)),
        ('unknown theorem',lambda x:x.update(name='Concise.NotInInventory')),
        ('wrong kind',lambda x:x.update(kind='definition')),
        ('extra field',lambda x:x.update(unexpected=True)),
        ('missing field',lambda x:x.pop('equal')),
        ('builtin/memo mismatch',lambda x:x.update(memoized_axioms=['propext'])),
        ('false agreement flag',lambda x:x.update(equal=False)),
        ('duplicate axioms',lambda x:x.update(builtin_axioms=['propext','propext'],memoized_axioms=['propext','propext'])),
        ('unexpected axiom',lambda x:x.update(builtin_axioms=['sorryAx'],memoized_axioms=['sorryAx'])),
        ('core axiom dependency',lambda x:x.update(builtin_axioms=['propext'],memoized_axioms=['propext']))]:
        payload=deepcopy(original);mutate(payload)
        reject(label,lambda payload=payload:validate_record(payload,plan))
    with tempfile.TemporaryDirectory(prefix='corruption-fixtures-',dir=D) as temp:
        T=Path(temp)
        for label,mutation in [
            ('truncated final JSON',lambda p:p.write_text('{')),
            ('corrupt record checksum',lambda p:atomic_json(p,{'record':original,'record_sha256':'bad'})),
            ('wrong record filename',lambda p:p.rename(p.with_name('bad.json'))),
            ('unexpected file',lambda p:(p.parent/'unexpected.txt').write_text('x'))]:
            folder=T/str(len(cases));folder.mkdir();save_record(folder,original,plan)
            mutation(folder/record_filename(original['name']))
            reject(label,lambda folder=folder:read_records(folder,plan))
        folder=T/'symlink';folder.mkdir();target=T/'record.json'
        atomic_json(target,{'record':original,'record_sha256':object_sha(original)})
        (folder/record_filename(original['name'])).symlink_to(target)
        reject('symlink completed record',lambda:read_records(folder,plan))
        folder=T/'pending';folder.mkdir();(folder/'.pending-interrupted').write_text('{')
        need(read_records(folder,plan)=={},'Incomplete temporary counted as complete')
        cases.append({'case':'interrupted atomic temp excluded','passed':True})
        for category in ['proof-source','toolchain','checker','compiled-artifact']:
            source=T/(category+'.fixture');source.write_bytes(b'original')
            b=deepcopy(plan['binding']);b['files']=[{'path':str(source),'resolved_path':str(source.resolve()),'sha256':file_sha(source)}]
            fixture={'schema':1,'binding':b,'binding_sha256':object_sha(b)}
            validate_plan(fixture);source.write_bytes(b'changed')
            reject('changed '+category,lambda fixture=fixture:validate_plan(fixture))
        b=deepcopy(plan['binding']);b['scope']='full-public-theorem-sweep'
        fixture={'schema':1,'binding':b,'binding_sha256':object_sha(b)}
        reject('narrowed full theorem inventory',lambda:validate_plan(fixture))
        fixture=deepcopy(plan);fixture['binding_sha256']='0'*64
        reject('plan binding checksum mismatch',lambda:validate_plan(fixture))
        fixture=deepcopy(plan);fixture['binding']['selected_names']*=2
        fixture['binding_sha256']=object_sha(fixture['binding'])
        reject('duplicate planned theorem',lambda:validate_plan(fixture))
    result={'status':'passed','scope':'Corruption/guard fixtures only; no fixture is accepted as mathematical axiom evidence.',
            'cases':cases,'case_count':len(cases),'actual_record_source':'sample-state/records',
            'test_source_sha256':file_sha(Path(__file__)),'store_source_sha256':file_sha(D/'store.py')}
    atomic_json(D/'store-regressions.json',result)
    print(__import__('json').dumps({'status':'passed','case_count':len(cases)},indent=2))

if __name__=='__main__':main()
