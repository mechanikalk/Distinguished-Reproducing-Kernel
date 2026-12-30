"""Single guarded standalone kernel comparison. No Lake, project imports or builds."""
import csv
import gzip
import json
import os
import re
import resource
import shutil
import sys
import tempfile
import hashlib
from pathlib import Path
from verify_exact import SOURCES, EXTENSIONS, HERE, ROOT, LEAN, NS, budget, digest, guard, make_source, require

from core import replay_inputs
from fold import inputs as fold_inputs

OLD = ROOT.parent / 'work-intrinsic-return-row-orbit'
OUT = HERE / 'standalone'
PORTABLE = set(SOURCES + EXTENSIONS)

def signed_providers(*targets):
    """Include local suppliers once in dependency order, using the original imports."""
    seen=set(PORTABLE)
    pending=set()
    out=[]
    def visit(name):
        if name in seen or not name.startswith('Signed'):
            return
        require(name not in pending, 'cyclic local dependency: '+name)
        pending.add(name)
        for dep in re.findall(r'^import (\w+)',(HERE/(name+'.lean')).read_text(),re.M):
            visit(dep)
        pending.remove(name)
        out.append(name)
        seen.add(name)
    for target in targets:
        visit(target)
    return out

MODS = signed_providers('SignedExactReport')
require(set(MODS)|PORTABLE=={p.stem for p in HERE.glob('*.lean')},'incomplete signed graph')
EXE = LEAN/'bin/lean'
# Lean.Shell multiplies -M by 1024^2. Use the largest whole MiB below 10 GB.
ALLOC = RSS = 10_000_000_000 // (1024 * 1024)
ARCHIVED_LIMITS = (2048, 2560)
START_STEPS = '-- BEGIN STREAMED INPUT\n'
END_STEPS = '-- END STREAMED INPUT\n'

SUPPORT = ['SignedFlipMotion','SignedFlipGrid','SignedFlipReturn','SignedExactBits']

SENTENCE = 'SignedExactSentence'
NEXT = {
    SENTENCE: ['SignedExactReport','SignedPointReport'],
    'SignedExactScale': [SENTENCE,'SignedReciprocal'],
}

def modules(search_only=False,sentence=False):
    require(not (sentence and search_only),'sentence needs the full geometry')
    return SUPPORT if search_only else MODS + (list(NEXT) if sentence else [])

def split_stream(source, search_only=False, sentence=False, fold=False):
    """Keep line numbers stable while feeding just the proof body to Lean's command elaborator."""
    require(source.count(START_STEPS)==source.count(END_STEPS)==1,'ambiguous stream delimiters')
    first,rest=source.split(START_STEPS)
    body,last=rest.split(END_STEPS)
    require(body.startswith('-- begin Signed') and
            re.findall(r'^-- begin (Signed\w+)$',body,re.M)==modules(search_only,sentence),
            'incomplete streamed proof body')
    require(re.findall(r'^-- search (\w+)$',body,re.M) == list(replay_inputs.modules(extended=search_only or sentence)),
            'incomplete search input')
    require((not fold or sentence) and
            re.findall(r'^-- fold (\w+)$',body,re.M)==(fold_inputs.ORDER if fold else []),
            'incomplete fold input')
    return first+last, '\n'*(first.count('\n')+1)+body

def check_files():
    sums=(OLD/'SHA256SUMS').read_bytes()
    require(digest(sums)=='7accbc4ca9798c817430581ba783bb2310b153a5c5348efef7985a97eca70b81','archive changed')
    pins=dict(row.split('  ',1)[::-1] for row in sums.decode().splitlines())
    for name in ['kernel-terms.gz','premise-check.txt','kernel-check.txt','audit.json.gz']:
        with (OLD/name).open('rb') as fp:
            require(hashlib.file_digest(fp,'sha256').hexdigest()==pins[name],name)
    require(digest(EXE.read_bytes())=='b48bc5ab229bd8b320a224b87e20fc428dba6fa8a1c054bd4fa6def846e19997',
            'wrong compiler for saved proof format')
    return pins

FIELD_INSTANCES = ['Concise.ClaudeModel.Fld.inst'+op for op in ('Add','Mul','Neg')] + [
    'Concise.FieldModel.'+inst for inst in ('ground','extensionField','Euclid.lineField','Euclid.complexField')]

def field_tactic():
    """Restore elaborator metadata and the pinned proof-producing tactic.
    The archived field structures and algebra lemmas are already replayed.
    Only emitted proof terms, never the tactic interpreter, enter the final kernel.
    """
    path=ROOT.parent/'work-field-witness/ClaudeField.lean'
    data=path.read_bytes()
    require(digest(data)=='ad8a506abc5fcc940eec1bb320a272a085c6f51b3fc050512729b566c233a253',
            'changed field tactic source')
    src=data.decode()
    fields=' '.join(FIELD_INSTANCES)
    return ('\nattribute [class] Concise.ClaudeModel.Fld\n'
            'attribute [reducible] Concise.FieldModel.Extension\n'
            'attribute [implicit_reducible] '+fields+'\n'
            'attribute [instance] '+fields+'\nnamespace Concise.ClaudeModel\n'
            +src[src.index('notation "𝟘"'):src.index('theorem addA ')]
            +src[src.index('namespace RingNF'):src.index('section Tests')]
            +'end Concise.ClaudeModel\n')

def assemble(search_only=False, sentence=False, fold=False):
    require(not fold or sentence,'fold needs the extended replay')
    if search_only:
        # Fast diagnostic that exercises the same proof checker with only
        # the signed lemmas needed for the two-table recording rule.
        exact,expected = 'import Init\n', []
    else:
        exact,expected=make_source()
        require((OUT/'Exact.lean').read_text()==exact,'stale standalone source')
    sections=[]
    local={}
    selected = modules(search_only,sentence)
    for m in selected:
        base = HERE/'next' if m in NEXT else HERE
        src=(base/(m+'.lean')).read_text()
        if m in NEXT:
            require(re.findall(r'^import (\w+)$',src,re.M)==NEXT[m] and
                    set(NEXT[m]) <= set(selected[:selected.index(m)]),'unexpected imports in '+m)
        if search_only and m=='SignedExactBits':
            src = (src[:src.index('/-- On the marked axis')] +
                   src[src.index('theorem hs_exact_verified '):src.index('/-- The names for false')] +
                   '#print axioms hs_exact_verified\n#print axioms hs_exact_register\nend '+NS+'\n')
        # Two definitions are already pinned and elaborated by the portable file.
        for module,name in [('SignedMate','hs_mate'),('SignedAltRectangle','hs_rectangle')]:
            if m!=module:
                continue
            match, = re.finditer(r'^def '+name+r' .*?(?=\n\n)',src,re.M|re.S)
            require(match.group() in exact and src.count('#print axioms '+name+'\n')==1, name)
            src=src[:match.start()].replace('/--','/-') + src[match.end():]
            src=src.replace('#print axioms '+name+'\n','')
        src=re.sub(r'\A(?:import [\w.]+\n)+','',src)
        require(src.count('namespace '+NS+'\n')==1,m)
        names=re.findall(r'^(?:theorem|def) (\w+)',src,re.M)
        require(sorted(names)==sorted(re.findall(r'^#print axioms (\w+)',src,re.M)),m)
        for name in names:
            full=NS+'.'+name
            local[full]=m
            expected.append(full)
        # The kernel walk below checks the union of the named closures once.
        # Avoid repeating the full dependency traversal for every statement.
        src=re.sub(r'^#print axioms (\w+)$',r'-- audited \1',src,flags=re.M)
        sections.append('-- begin '+m+'\n'+src)
    search,inputs = replay_inputs.material(extended=search_only or sentence)
    sections.extend(search)
    for n,(m,_,_,_) in inputs.items():
        local[n]=m
        expected.append(n)
    if fold:
        blocks,additions=fold_inputs.material()
        sections.extend(blocks)
        for n,(m,_,_) in additions.items():
            local[n]=m
            expected.append(n)
    body='\n'.join(sections)
    require(len(set(expected))==len(expected),'duplicate roots')
    require(not re.search(r'\b(?:sorry|admit|axiom|unsafe|native_decide|run_cmd|extern|partial|implemented_by|import)\b|#(?:eval|reduce)',body),'unexpected command')
    checker=(OLD/'premise-check.txt').read_text()
    # Use the archived kernel replay, constructor checks and telescope classifier exactly.
    def span(a,b):
        return checker[checker.index(a):checker.index(b,checker.index(a))]
    helpers=span('open Lean\n\nprivate def named','private def directRoot')
    replay=span('  let start ← mkEmptyEnvironment 0','  let mut records :=')
    classify=span('  let mut records :=','  IO.FS.writeFile "binders.json"')
    classify=classify.replace('let some (.thmInfo h)', 'let some h').replace('n.toString, Json.arr args, named target.getUsedConstantsAsSet.toList','n.toString, toJson (kindOf h), Json.arr args')
    # Apply the old recording checker to every theorem in this NEW closure.
    code=(OLD/'kernel-check.txt').read_text()
    record=code[code.index('  let mut rowEnv :='):code.index('  -- Check both original tables together')]
    template=(HERE/'bridge-check.txt').read_text().replace('-- RECORD',record)
    if fold:
        marker='  -- Include theorem projections'
        require(template.count(marker)==1,'missing mixed history insertion point')
        template=template.replace(marker,(ROOT/'fold'/'route-check.txt').read_text()+marker)
    if search_only:
        require(template.count('.hs_exact_selected_model')==1,'missing negative control')
        template=template.replace('.hs_exact_selected_model','.pg_models')
    header,footer=template.split('-- PROOFS BELOW')
    header=header.replace('-- KERNEL FUNCTIONS',helpers)
    footer=footer.replace('-- REPLAY',replay).replace('-- COUNT PREMISES',classify)
    imports=['Lean.Replay','Lean.Elab.Command','Lean.Util.FoldConsts','Lean.Namespace',
             'Lean.Elab.Tactic.Basic','Lean.Meta.Tactic.Delta','Lean.Elab.Deriving.BEq',
             'Lean.Elab.Deriving.Inhabited','Lean.Elab.Deriving.DecEq','Lean.Parser.Module']
    stream=(HERE/'bridge-stream.txt').read_text()
    tactic='' if search_only else field_tactic()
    source=exact.replace('import Init\n',''.join('import '+m+'\n' for m in imports),1)+'\n'+header+tactic+'\n'+stream+START_STEPS+body+'\n'+END_STEPS+footer
    # The additional geometry proofs extend the source text beyond 2 MiB.
    # This bounds the combined source file only. Worker and RSS limits are independent.
    require(len(source.encode())<(2_359_296 if fold else 2000000) and re.findall('^import (.*)',source,re.M)==imports,'not standalone')
    # Choose only the dependency closure of providers used by this comparison.
    with gzip.open(OLD/'audit.json.gz') as f:
        entries={n:(m,k,d) for n,m,k,s,d in json.load(f)['entries']}
    with (HERE/'uses.tsv').open() as f:
        needed={r['identifier'] for r in csv.DictReader(f,delimiter='\t')
                if r['consumer'] in selected and r['identifier'].split('.')[-1] in body}
    if not search_only:
        needed.update(FIELD_INSTANCES)
    tokens=set(re.findall(r"\b[\w']+\b",body))
    for n in entries:
        if n.startswith('Concise.') and n.split('.')[-1] in tokens and len(n.split('.')[-1])>2:
            needed.add(n)
    done=set()
    todo=list(needed)
    while todo:
        n=todo.pop()
        if n in done:
            continue
        done.add(n)
        todo.extend(entries[n][2])
    require(len(done)<=14313,'unexpected archive closure')
    return source,expected,local,sorted(done)

def run(source,expected,load,search_only=False,sentence=False,fold=False):
    budget()
    guard.check(os.getpid())
    guard.LEAN_MB,guard.RSS_MB=ALLOC,RSS
    stopped=None
    with tempfile.TemporaryDirectory(prefix='concise-bridge-') as t:
        tmp=Path(t)
        with gzip.open(OLD/'kernel-terms.gz','rb') as a,(tmp/'proofs').open('wb') as b:
            shutil.copyfileobj(a,b)
        driver,steps=split_stream(source,search_only,sentence,fold)
        (tmp/'Bridge.lean').write_text(driver)
        (tmp/'Steps.lean').write_text(steps)
        (tmp/'load').write_text('\n'.join(load))
        (tmp/'roots').write_text('\n'.join(expected))
        saved=Path.cwd()
        try:
            os.chdir(tmp)
            print(f'Starting one Lean worker, -M{ALLOC}, RSS stop {RSS} MiB.',flush=True)
            with tempfile.TemporaryFile('w+b') as log:
                out=os.dup(1)
                try:
                    os.dup2(log.fileno(),1)
                    rc=guard.main(str(EXE),['-DElab.async=false','-DwarningAsError=true','-DmaxErrors=180','-R',str(tmp),str(tmp/'Bridge.lean')])
                except guard.Stopped as exc:
                    stopped=exc
                    rc=75
                finally:
                    os.dup2(out,1)
                    os.close(out)
                log.seek(0)
                lines=log.read(2097152).decode(errors='replace').splitlines()
                if rc:
                    for line in lines:
                        if 'error' in line or 'depends on axioms:' in line:
                            print(line.split('Bridge.lean:')[-1].replace(NS+'.','')[:230])
                print('\n'.join(re.sub(r'^.*?Bridge\.lean:', '', line.replace(NS+'.','')) for line in lines
                    if 'does not depend on any axioms' not in line and '[sorryAx]' not in line)[:52000],flush=True)
        finally:
            os.chdir(saved)
        peak=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss / (1024**2 if sys.platform=='darwin' else 1024)
        print(f'Child peak RSS {peak:.1f} MiB',flush=True)
        if stopped is not None:
            raise stopped
        require(rc==0,'standalone comparison failed')
        result=json.loads((tmp/'report.json').read_text())
        if fold:
            require((tmp/'route-count.txt').read_text()==str(result[2]),'incomplete mixed history run')
        return result,peak

def main(args=None):
    args=sys.argv[1:] if args is None else args
    fold = args[-1:]==['--fold']
    sentence = fold or args[-1:]==['--sentence']
    if sentence:
        args = args[:-1]
    search_only = not sentence and args==['--run','--search']
    require(search_only or args in [[],['--run'],['--source']],
            'use --run, --source or no option, optionally followed by --sentence or --fold, or --run --search')
    pins=check_files()
    source,expected,local,load=assemble(search_only,sentence,fold)
    driver,steps=split_stream(source,search_only,sentence,fold)
    key={'source':digest(source.encode()),'driver':digest(driver.encode()),'steps':digest(steps.encode()),
         'archived_terms':pins['kernel-terms.gz'],
         'loaded':digest('\n'.join(load).encode()),'roots':expected,'compiler':digest(EXE.read_bytes()),
         'threads':1,'async_elaboration':False,'allocation_mib':ALLOC,'rss_guard_mib':RSS}
    print('Standalone bridge',len(expected),'declarations,',len(load),'earlier dependencies',key['source'],flush=True)
    if '--source' in args:
        return
    write='--run' in args
    prefix='fold' if fold else 'sentence' if sentence else 'bridge'
    path=OUT/(prefix+'-receipt.json')
    if write:
        result,peak=run(source,expected,load,search_only,sentence,fold)
        receipt={'input':key,'peak_mib':round(peak,1),'result':result}
        if fold:
            receipt['mixed_history_count']=result[2]
    else:
        receipt=json.loads(path.read_text())
        # Previously verified receipts retain their original, smaller guard.
        # Validate their original limits too. Never relabel a saved run.
        if not sentence and receipt['input'].get('allocation_mib')==ARCHIVED_LIMITS[0]:
            key['allocation_mib'],key['rss_guard_mib']=ARCHIVED_LIMITS
        require(receipt['input']==key,'stale bridge receipt')
        result=receipt['result']
    require(0<receipt['peak_mib']<key['rss_guard_mib'],'missing peak or guard threshold exceeded')
    total,extra,registered,bit_count,reached,used_proofs,delta,records=result
    require(total==14313+len(delta) and registered==11278+sum(k=='theorem' for _,k,_ in delta),
            'incomplete archive or new proof inventory')
    require(total>=reached>=used_proofs and registered>=used_proofs,'invalid dependency counts')
    print('Selected roots use',reached,'declarations including',used_proofs,'theorems.')
    require(bit_count==registered,'incomplete two-table readback')
    if fold:
        require(receipt.get('mixed_history_count')==registered,'incomplete mixed history receipt')
        print('Mixed evaluation and recording paths:',registered,'theorems.')
    require(total>=registered>=sum(k=='theorem' for _,k,_ in records),'recording count')
    classified=set(expected) | {n for n,k,_ in delta if k=='theorem'}
    require(len(records)==len(classified) and {r[0] for r in records}==classified,'wrong binder inventory')
    inventory=['name\tkind\touter_binders\tproposition_arguments\targument_names\taxioms']
    for n,kind,binders in records:
        premises=[x[0] for x in binders if x[1]]
        inventory.append('\t'.join([n,kind,str(len(binders)),str(len(premises)),','.join(premises),'[]']))
        if n.endswith(('.hs_exact_witness','.hs_exact_selected_model','.hs_exact_joint_model','.hs_exact_geometry_model','.hs_exact_common_model','.hs_exact_recorded_model','.hs_exact_sentence_model','.hs_exact_scale_model','.sr_fold_model','.sr_fold_unit_model','.hs_route_model','.scFold_single','.scFold_zero')):
            require(not binders and kind=='theorem',n)
        if n==NS+'.hs_one_datum':
            require(kind=='theorem' and [b[1:] for b in binders]==
                    [[False,'sort',[]],[False,'forall',[]]],'expected just a carrier and a relation')
        if n.endswith(('.hs_exact_select','.hs_exact_datum','.hs_exact_joint_selection','.hs_exact_arithmetic','.hs_exact_geometry','.hs_exact_separate','.hs_exact_expansion')):
            require([x[2] for x in binders if x[1]]==['Concise.ContactInput.datum'],n)
    if search_only:
        print('Search diagnostic only.',len(expected),'roots.',registered,'theorems. No receipt replaced.')
        return result
    files={path:json.dumps(receipt,sort_keys=True,separators=(',',':'))+'\n',
           OUT/(prefix+'-premises.tsv'):'\n'.join(inventory)+'\n'}
    for p,data in files.items():
        if write:
            p.write_text(data)
        require(p.read_text()==data,p.name)
    print('Trust zero replay:',total,'declarations,',extra,'additional generated recursors.',
          len(expected),'roots,',len(records)-len(expected),'additional helper theorem(s),',registered,'theorem recordings and two-table readbacks, no axioms or quotient primitives. Peak',receipt['peak_mib'],'MiB.')

    return result

if __name__=='__main__':
    try:
        main()
    except guard.Stopped as exc:
        print('Guard stopped the standalone check.',exc,file=sys.stderr)
        sys.exit(75)
