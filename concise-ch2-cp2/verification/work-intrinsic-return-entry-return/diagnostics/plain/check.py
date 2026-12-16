"""Offline consistency checks. Only replay.py invokes the Lean kernel."""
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
    require(checked_input()==(ROOT/'replay-input.txt').read_text(),'Changed replay program')
    log=(ROOT/'replay.log').read_text().splitlines()
    require(log==["'"+n+"' does not depend on any axioms" for n in local]+[
        'Corrupted proof rejected',
        'Verified '+str(len(members))+' paired memberships under rf_solution for all n and m'],
        'Axiom, negative control or recording evidence incomplete')
    require(d['trust']==0 and len(entries)==len(d['entries'])==11353,'Replay scope')
    require(len(set(d['generated']))==len(d['generated'])==106 and
            set(d['generated']).isdisjoint(entries),'Unexpected additional recursors')
    require(members=={n for n,r in entries.items() if r[2]=='theorem'} and
            len(d['members'])==len(members)==8765,'Proof coverage')
    require(len(inherited)==8623 and inherited<=members,'Prior names missing')
    require(len(own)==150 and len(members&own)==139,'Extension coverage')
    require(len(modules())==44 and len(local)==150,'Module inventory')
    additional=members-inherited-own
    require(len(additional)==3 and {n.split('.')[-1] for n in additional}==
            {'norms_central','norm_commutator','norm_commutator_product'} and
            all(entries[n][1]=='NativeAntipodeCentral' for n in additional),
            'Unexpected extra proofs')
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
    elementary=['literal','basis','frame','comparison','beforeCycle','coherence',
                'equivalence','arithmetic','product','motion','phase','geometry']
    for k in elementary+['faces','formula','recording','recovery','summary']:
        require(sets[k]<=sets['direct'],k)
    require(not any('Concise.'+p in n for n in sets['direct'] for p in
            ['FieldModel.','ClaudeModel.','Hamilton.','ThirdLab.']),'Model used by abstract proof')
    for k in ['summary','arithmetic','formula','recovery']:
        require(not any('TransverseLab' in n for n in sets[k]),'Skew interface used by recovery')
    require(NS+'ent_datum' in sets['recovery'] and NS+'ent_inhabited' not in sets['recovery'] and
            'Concise.ReturnInput.datum' in sets['recovery'],'Recovery input')
    for k in elementary:
        require(not {'Nat','Bool'}&sets[k],k)
        require(not {'rf_solution','fold_record','Dual'} & {n.split('.')[-1] for n in sets[k]},k)
    for k in ['comparison','beforeCycle','frame']:
        require(not {'ent_datum','pmx_datum','cpx_datum','rs_test','uc_process','gr_return','ex_joint'} &
            {n.split('.')[-1] for n in sets[k]},'Cyclic dependency '+k)
    for k in ['inhabited','independence']:
        require(any('Concise.FieldModel.' in n for n in sets[k]),'Missing concrete witness')
    basis=sets['basis']
    definitions={n for n in basis if n.startswith('Concise.')}
    require(len(definitions)==15 and len(basis)==28 and basis.isdisjoint(members) and
            all(entries[n][2]=='definition' for n in definitions),'Unexpected datum')
    require(sets['literal']==(basis-definitions)|{'Concise.ReturnInput.datum'} and
            all(entries[n][1] in {'Init.Prelude','Init.Core'} for n in basis-definitions),
            'Independent statement has extra dependencies')
    require(sha(BASE/'coherence-history.json')=='433f8caf16841e4ed6e759955a36368d878804f4468d339916f25e7510abdcf3',
            'Changed historical ledger')
    print('Checked',len(entries),'submitted declarations +',len(d['generated']),'recursors,',
          len(members),'theorems including',len(inherited),'prior proofs')
    return entries,members,sets,local,own

def documents(e,members,sets,local,own):
    labels={
        'literal':'Standalone input',
        'basis':'Equivalent modular input',
        'frame':'Equivalence of marked hypotheses',
        'comparison':'Existence and uniqueness of each table entry',
        'beforeCycle':'Projective identification and polarity',
        'coherence':'From shared readings to full agreement',
        'equivalence':'Equivalence to the previous datum',
        'arithmetic':'Arithmetic from the comparison and one displacement',
        'product':'Product on the original axis',
        'motion':'Distinguishing motions and the exceptional case',
        'phase':'Algebraic criterion and translation',
        'geometry':'Tests in the skew plane models',
        'faces':'Shared comparison and its two levels',
        'formula':'Reconstruction of the full cubic formulas',
        'summary':'Two faces and return from the standalone input',
        'recovery':'Full recovery from the standalone input',
        'recording':'Return and exact meaning of membership',
        'inhabited':'Unconditional example',
        'independence':'Growing quaternion counterexample',
        'newproofs':'All 150 local declarations',
        'direct':'Abstract results and conditional model comparisons'}
    scope=['# What each proof uses','',
        'Each row counts a transitive dependency closure. The rows overlap. A check mark means the indicated declaration occurs somewhere in the closure. The full names and edges are stored in [the graph](audit.json.gz).','',
        '| Scope | Declarations | Theorem proofs | Nat | Bool | Constructed field |',
        '|---|---:|---:|:---:|:---:|:---:|']
    for k,label in labels.items():
        group=sets[k]
        flags=['✓' if i else '–' for i in ['Nat' in group,'Bool' in group,
           any('Concise.FieldModel.' in n or 'Concise.ClaudeModel.' in n for n in group)]]
        scope.append(f'| {label} | {len(group):,} | {len(group&members):,} | '+ ' | '.join(flags)+' |')
    scope+=[f'| Combined replay | {len(e):,} | {len(members):,} | ✓ | ✓ | ✓ |','',
      'The arithmetic proof avoids both Nat and Bool. Full recovery uses natural numbers for paths and recording depths, and a Boolean to label the signs. The skew plane interface occurs only in the model comparisons.','',
      '## What enters the datum','',
      'The project definitions below are all the project constants in the type and body of ent_datum, including their transitive dependencies. The last column lists the project names used directly.','',
      '| Definition | Module | Direct project dependencies |','|---|---|---|']
    project={n for n in sets['basis'] if n.startswith('Concise.')}
    for n in sorted(project):
        mod=e[n][1]
        name=n.split('.')[-1]
        deps=', '.join(sorted(x.split('.')[-1] for x in set(e[n][4])&project)) or '–'
        scope.append(f'| {name} | {mod} | {deps} |')
    scope+=['','The remaining 13 names are '+', '.join(sorted(sets['basis']-project))+'.','',
        'The exact proof type of every new theorem, including every hypothesis, is in the [inventory](inventory.md).']
    short=lambda s:s.replace(NS,'').replace('Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.','State.')
    def role(n):
        return ', '.join(labels[k] for k,g in sets.items() if k not in ('newproofs','direct') and n in g) or 'Supporting result'
    inventory=['# Local declarations','',
        'The 139 named theorems and 11 definitions in the new modules are listed here. Namespaces are shortened for display. The [complete graph](audit.json.gz) retains the original types and edges, including all predecessors and generated helpers.','']
    for mod in sorted(set(modules())-INHERITED):
        inventory+=['## '+mod,'']
        path=modules()[mod]
        lines=path.read_text().splitlines()
        for n,(m,k) in local.items():
            if m!=mod: continue
            name=n.split('.')[-1]
            line=next(i+1 for i,s in enumerate(lines) if re.match('^'+k+' '+name+r'\b',s))
            inventory+=[f'### [{name}]({mod}.lean#L{line})','',k.capitalize()+' · '+role(n),'',
                chr(96)*3+'lean',short(e[n][3]),chr(96)*3,'']
    ordered=['summary','recovery','formula','faces','arithmetic','recording','geometry','inhabited','independence']
    body=['theorem\tmodule\t'+'\t'.join(ordered)+'\tpaired_recording\tstatement_json']
    for name in sorted(members):
        body.append('\t'.join([name,e[name][1]]+[str(int(name in sets[k])) for k in ordered]+
                  ['1',json.dumps(e[name][3],ensure_ascii=False)]))
    scope+=['','The [proof index](proof-index.tsv) gives the full printed theorem types and scope membership. A 1 means the proof occurs in that dependency closure. A 0 says nothing about whether the theorem can be derived by another proof.']
    return {'proof-index.tsv':'\n'.join(body)+'\n','scopes.md':'\n'.join(scope)+'\n','inventory.md':'\n'.join(inventory)+'\n'}

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--save',action='store_true')
    args=ap.parse_args()
    for f,data in documents(*read()).items():
        if args.save:
            (ROOT/f).write_text(data)
        else:
            require((ROOT/f).read_text()==data,'Report changed '+f)
    subprocess.run([sys.executable,'-B','ledger.py'],cwd=ROOT,check=True)
    if not args.save:
        for line in (ROOT/'SHA256SUMS').read_text().splitlines():
            checksum,path=line.split('  ',1)
            require(sha(ROOT/path)==checksum,'File changed '+path)
    print('Verified saved evidence and historical comparison')
