"""Offline consistency checks. Use replay.py or isolated.py for kernel checks."""
from replay import (ROOT, BASE, NS, INHERITED, checked_input, declarations, modules,
                    scopes, require, sha)
import argparse, gzip, json, subprocess, sys, re, collections

def read():
    d=json.load(gzip.open(ROOT/'audit.json.gz'))
    entries={r[0]:r for r in d['entries']}
    members=set(d['members'])
    local=declarations()
    own={n for n,(m,k) in local.items() if m not in INHERITED}
    prior=json.load(gzip.open(BASE/'audit.json.gz'))
    inherited=set(prior['members'])
    require(all(r==entries[r[0]] for r in prior['entries']),'Changed prior type, owner, kind or edges')
    require(sha(BASE/'ReturnSingleInput.lean')=='9998cc0f028955010bfe0eca93e887ce11e632dad8b19b391389babf66b932ec','Changed standalone input')
    require(sha(BASE/'ReturnRowInput.lean')=='ca0cb410c5f06a9d842729e52a76573ccf0d12a8cce57dd8377fae22d0d19448','Changed row input')
    require(checked_input()==(ROOT/'replay-input.txt').read_text(),'Changed replay program')
    log=(ROOT/'replay.log').read_text().splitlines()
    require(log==["'"+n+"' does not depend on any axioms" for n in local]+[
        'Corrupted proof rejected',
        'Verified '+str(len(members))+' arbitrary recording chains under au_solution',
        'Verified '+str(len(members))+' arbitrary recording chains under rax_solution',
        'Verified '+str(len(members))+' paired memberships under rf_solution for all n and m'],
        'Axiom, negative control or recording evidence incomplete')
    require(d['trust']==0 and len(entries)==len(d['entries'])==14117,'Replay scope')
    require(len(set(d['generated']))==len(d['generated'])==107 and
            set(d['generated']).isdisjoint(entries),'Unexpected additional recursors')
    require(members=={n for n,r in entries.items() if r[2]=='theorem'} and
            len(d['members'])==len(members)==11120,'Proof coverage')
    require(len(prior['entries'])==13858 and len(inherited)==10904 and inherited<=members,'Prior names missing')
    require(len(own)==231 and len(members&own)==216,'Extension coverage')
    require(len(modules())==16 and len(local)==231,'Module inventory')
    require(len(members-inherited-own)==0, 'Additional inherited proofs')
    blocked=set((ROOT/'forbidden.txt').read_text().splitlines())
    for n,(key,m,k,t,edges) in entries.items():
        require(k in {'definition','theorem','constructor','inductive','recursor','opaque'} and
            not n.startswith(('Mathlib','Drk','sorryAx')) and m not in blocked and
            not m.startswith(('Mathlib','Drk','Energy')) and n not in
            {'Classical.choice','Quot.sound','propext'} and set(edges)<=entries.keys(), n)
    for n,(m,k) in local.items():
        require(entries[n][1]==m and (k=='theorem')==(n in members),'Wrong owner or kind '+n)
    sets={k:set(d[k]) for k in [*scopes(),'direct']}
    for k,names in sets.items():
        require(len(names)==len(d[k]) and names<=entries.keys() and
                all(set(entries[n][4])<=names for n in names),'Broken graph '+k)
    for k,roots in scopes().items():
        seen=set()
        work=list(roots)
        while work:
            n=work.pop()
            if n not in seen:
                seen.add(n)
                work.extend(entries[n][4])
        require(seen==sets[k],'Not the dependency closure of '+k)
    require(sets['pure']==sets['direct'],'Abstract replay scope')
    for key in ['pure','direct','calculation']:
        require(not any(n.startswith(('Nat.', 'Bool.', 'Concise.ClaudeModel.',
            'Concise.FieldModel.', 'Concise.ThirdLab.', 'Concise.ThreeField.',
            'Concise.Hamilton.')) or n in ('Nat','Bool') for n in sets[key]), 'Model '+key)
    literal={'And','Or','Exists','Iff','Not','False','And.intro','Or.inl','Or.inr',
             'Exists.intro','Iff.intro','Concise.ContactInput.rows'}
    require(sets['literal']==literal,'Literal uses extra constants')
    atoms=literal-{'Concise.ContactInput.rows'}
    require(sets['input']==atoms | set(scopes()['input']) and len(sets['input'])==24,
            'Reading definitions use extra constants')
    require(sets['transverse']==atoms|{'Concise.ContactInput.transverse'}, 'Extra transverse primitives')
    oldSource=(BASE/'ReturnRowInput.lean').read_text().split('def rows ',1)[1].split('#print axioms')[0]
    newSource=(BASE/'UnitInput.lean').read_text().split('def unscaled ',1)[1].split('#print axioms')[0]
    clause='        (Q a e → twice H a e) ∧\n'
    require(oldSource.count(clause)==1 and oldSource.replace(clause,'')==newSource,'Unexpected input change')
    require(sha(BASE/'UnitInput.lean')=='a0564c9501bfe59d1f36280b965c79897132d699c0dce257f6d6fca31dab2f9a',
            'Changed unscaled input')
    earlier=newSource
    edits=[('∃ e o f M D P,','∃ e o f M P,'),
           ('turn D ∧ D f e','(¬ ∀ t, ¬ Q f t)'),
           ('∃ H J i u v,','∃ H J i,'),
           (' D e u ∧ D i v ∧ H u v ∧','')]
    for before,after in edits:
        require(earlier.count(before)==1,'Check prior clause '+before)
        earlier=earlier.replace(before,after)
    current=(ROOT/'InterInput.lean').read_text().split('def transverse ',1)[1].split('#print axioms')[0]
    require(current==earlier and sha(ROOT/'InterInput.lean')==
            'b8b80c86780ed55b85462c4a640c0ff0b4e3c753c6ed617f380a86e96a7ca999','Unexpected transverse input change')
    require(sha(BASE/'RowObservation.lean')=='d0c0266f03523576ff64a5282770c1facb937be08dec12ba63cf078c38481617',
            'Changed observation definition')
    require(sha(ROOT/'prior/TransportInput.lean')=='2299eac4e0b0099974aa3d1047d0f74beec7851172eee31b6e425d87054550ee',
            'Changed standalone transport input')
    require(sha(ROOT/'prior/PolarInput.lean')=='edb76d801a925edd4ade0b0040e4f30bb95712b290cf07bcf416a593ccda8f4e',
            'Changed opposite or motion test')
    banned={'DistinctAxis','rw_indexed','rw_solution','rw_axis_codes','sgl_frame','sgl_datum',
            'datum','phase','squares','Start','Plus','Times','rf_solution',
            'ls_marked','rg_recur','ProjectiveScale','pure_register'}
    require(not {n.split('.')[-1] for n in sets['pure']} & banned,'Upstream arithmetic or frame')
    def tails(k):
        return {n.split('.')[-1] for n in sets[k]}
    require(sets['pure']<=sets['alllocal'] and
            len(sets['pure'])==1164 and len(sets['pure']&members)==922,'Direct scope')
    require(all(sets[k]<=sets['pure'] for k in ('turn','period','frame','comparison',
            'interchange','selection','reference','tables','return','calculation','operators')), 'Source scope')
    require(sets['transverse']<=sets['return'] and sets['transverse']<=sets['frame'],'Missing input')
    old={'unscaled','un_at','un_grid','un_marked','rw_at','rw_marked','rw_grid','rows',
         'rt_contact','rt_cycle','rt_return'}
    ops={'am_mul','IntrinsicSum','ap_value','am_star','ro_positive','shiftBy'}
    downstream={'ac_compact','ac_partner','rf_action','rax_rule','rax_admits','rax_observe',
                'observe','rpow_at','rgc_eval','rax_solution','au_solution','readings'}
    for k in ('turn','period','frame','counter'):
        require(not tails(k) & (old|ops|downstream), 'Prior geometry or arithmetic in '+k)
    require(not tails('turn') & {'dc_closed','dc_marked','dc_period','dc_normalize','ixc_swap'}, 'Late turn premise')
    require(not tails('interchange') & (old|downstream) and
            {'am_mul','IntrinsicSum','ap_value','am_star'}<=tails('interchange'),'Swap premise')
    require(not tails('calculation') & downstream and not tails('operators') & downstream,'Prior readings')
    require(sets['period']<=sets['frame'] and sets['turn']<=sets['frame']<=sets['selection'] and
            sets['interchange']<=sets['selection']<=sets['calculation'] and
            {'il_origin','il_turn','dc_period','dc_normalize'}<=tails('frame') and
            {'dc_av_anchor','dc_av_unique','dc_av_contact','dc_ap_formula','ixc_compare','ixc_commute',
             'ixc_restore'}<=tails('selection') and
            {'ixc_operators','ixc_unitary','ixc_skew','ixc_path','ixc_adjoint','ixc_values','ixc_frame',
             'ixc_restore','au_register','pz_build'}<=tails('return'), 'Recovery chain')
    require(len(sets['calculation'])==510 and len(sets['calculation']&members)==382 and
            len(sets['frame'])==210 and len(sets['frame']&members)==133,'Interchange scope')
    require(len(sets['operators'])==700 and len(sets['operators']&members)==563 and
            sets['operators']<=sets['return'],'Operator coverage')
    require(len(sets['models'])==10629 and len(sets['models']&members)==8236 and
            {'tx_pair','un_examples','ixc_examples'}<=tails('models'),'Examples')
    require(sets['counter']<=sets['obstruction'] and len(sets['counter'])==90 and
            {'ILPoint','il_thin','il_counter'}<=tails('counter'),'Finite obstruction')
    def body(file,name):
        return (ROOT/file).read_text().split('def '+name+' ',1)[1].split('\n\n',1)[0]
    require(body('InterLive.lean','il_raw').replace(' (¬ Origin Q f) ∧','')==
            body('InterCounter.lean','il_thin'),'Counterexample omits another condition')
    old={r[0] for r in prior['entries']}
    auto={NS+'ILPoint.'+s for s in ('blank','first','second','third','rec','casesOn')}
    extra=set(entries)-set(local)-old
    require(len(extra)==28 and auto<=extra and all('.match_' in n and n.split('.match_')[0] in local and
            entries[n][2]=='definition' and entries[n][1]==local[n.split('.match_')[0]][0]
            for n in extra-auto),'Additional declarations')
    return d,entries,sets,members,local,{n for n,m,k,t,e in prior['entries']}

def inventory(d,entries,sets,members,local,prior):
    answers={}
    rows=['name\tmodule\tkind\torigin\tchecked_recording\tscopes\tstatement']
    for n,m,k,t,edges in d['entries']:
        tag='predecessor' if n in prior else 'local' if n in local else 'dependency'
        proofs='all three checks' if n in members else '-'
        ss=','.join(key for key,v in sets.items() if n in v)
        rows.append('\t'.join([n,m,k,tag,proofs,ss,' '.join(t.split())]))
    answers['proof-index.tsv']='\n'.join(rows)+'\n'
    out=['# Inventory of proof dependencies','','Each row is the full transitive closure of the indicated roots. Counts overlap. See [proof-index.tsv](proof-index.tsv) for every statement and its scopes.','','| Scope | Declarations | Theorems |','|---|---:|---:|']
    for key,v in [*sets.items(),('cumulative',set(entries))]:
        out.append(f'| {key} | {len(v):,} | {len(members&v):,} |')
    out.extend(['','## Local declarations','','These statements are printed from Lean. Types retain the quantifiers and premises in the checked terms.',''])
    for n,(m,k) in local.items():
        lines=(ROOT/(m+'.lean')).read_text().splitlines()
        name=n.rsplit('.',1)[1]
        line=next(i for i,t in enumerate(lines,1) if t.startswith(k+' '+name+' ') or t==k+' '+name)
        out.extend([f'### [{name}]({m}.lean#L{line})','','```lean',entries[n][3],'```',''])
    answers['Inventory.md']='\n'.join(out)+'\n'
    return answers

def validate_files(d,sets,members):
    from isolated import scripts
    from layers import program
    from field import rows_program
    from zipfile import ZipFile
    import hashlib
    writer,checker=scripts()
    require((ROOT/'kernel-export.txt').read_text()==writer and
            (ROOT/'kernel-check.txt').read_text()==checker,'Cumulative checker drift')
    for key,archive in [('frame','Frame.zip'),('operators','Operators.zip'),('calculation','Interchange.zip'),('pure','Recovery.zip')]:
        # Include the second proof-registration theorem in the recovery archive.
        names=sets[key] | ({NS+'rax_register'} if key=='pure' else set())
        expected=[[n,k,es] for n,m,k,t,es in d['entries'] if n in names]
        require(all(set(edges)<=names for _,_,edges in expected),'Incomplete reduced graph')
        src=rows_program(expected,key) if key!='pure' else program(key,expected)
        slug='field' if key=='calculation' else key
        log=(ROOT/(slug+'-kernel.log')).read_text()
        require(src==(ROOT/(slug+'-kernel.txt')).read_text(),'Reduced program mismatch '+key)
        require('Corrupted proof rejected' in log and
            f"Replayed {len(expected)} declarations, {len(names&members)} theorems," in log and
            'at trust level zero' in log,'Missing reduced replay '+key)
        if key=='pure':
            require(f'Verified {len(names&members)} arbitrary recording chains under au_solution' in log and
                    f'Verified {len(names&members)} arbitrary recording chains under rax_solution' in log,
                    'Abstract recording coverage')
        with ZipFile(ROOT/archive) as z:
            require(z.testzip() is None and z.read('Check.lean')==src.encode() and
                    z.read('expected.log')==log.encode() and
                    json.loads(gzip.decompress(z.read('edges.json.gz')))==expected,
                    'Reduced evidence '+key)
            for line in z.read('SHA256SUMS').decode().splitlines():
                digest,path=line.split('  ',1)
                require(hashlib.sha256(z.read(path)).hexdigest()==digest,path)
            for path in z.namelist():
                if path.startswith('source/'):
                    name=path.split('/')[-1]
                    loc=ROOT/name if (ROOT/name).is_file() else BASE/name
                    require(z.read(path)==loc.read_bytes(),name)
    independent=(ROOT/'independent.log').read_text()
    require('All eighteen standalone statements match the proof data' in independent and
            'Corrupted proof rejected' in independent and
            f'Verified {len(members)} arbitrary recording chains under au_solution' in independent and
            f'Verified {len(members)} arbitrary recording chains under rax_solution' in independent and
            f'Verified {len(members)} paired memberships under rf_solution for all n and m' in independent and
            f"Replayed {len(d['entries']):,} declarations and matched the saved dependency graph at trust level zero." in independent,
            'Independent replay coverage')
    fresh=(ROOT/'fresh-build.log').read_text()
    require(set(re.findall(r'^Building (\w+)$',fresh,re.M))==set(modules()) and
            'Traceback' not in fresh and 'Verified ' in fresh, 'Fresh build coverage')
    from premises import program as premise_program, check as premise_check
    rows=json.load(gzip.open(ROOT/'binders.json.gz'))
    require((ROOT/'premise-check.txt').read_text()==premise_program() and
            (ROOT/'premises.tsv').read_text()==premise_check(rows),'Binder evidence drift')
    require(sum(any(a[1] for a in args) for n,args,_ in rows)==9827 and
            sum(not args for n,args,_ in rows)==138,'Outer argument count')
    require((ROOT/'mutation.log').read_text().count('Stored proof data rejected')==9 and
            (ROOT/'mutation.log').read_text().count('after changing transverse input')==4 and
            all('after changing '+k in (ROOT/'mutation.log').read_text()
                for k in ('oppositeTotal','stableColumn')) and
            'replacing exchange with a repeated cell' in (ROOT/'mutation.log').read_text() and
            'weakening the comparison clause' in (ROOT/'mutation.log').read_text(),'Missing input controls')
    for k in ('frame','operators','field','pure'):
        require((ROOT/(k+'-kernel.log')).read_text() in (ROOT/'archives.log').read_text(),
                'Packaged replay log mismatch '+k)
    for script in ['review.py','ledger.py','historical.py','history/inspect_types.py','history/axioms.py']:
        subprocess.run([sys.executable,'-B',script],cwd=ROOT,check=True)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--inventory',action='store_true',help='Update the generated inventory only')
    a=p.parse_args()
    d,entries,sets,members,local,prior=read()
    for path,body in inventory(d,entries,sets,members,local,prior).items():
        if a.inventory: (ROOT/path).write_text(body)
        else: require((ROOT/path).read_text()==body,'Changed inventory '+path)
    if not a.inventory:
        validate_files(d,sets,members)
        manifest=ROOT/'SHA256SUMS'
        if manifest.exists():
            for line in manifest.read_text().splitlines():
                digest,name=line.split('  ',1)
                require(sha(ROOT/name)==digest,name)
    print(len(entries),'declarations,',len(members),'theorems,',len(local),'local declarations')
    print('Inventory written' if a.inventory else 'Offline evidence checks passed')
