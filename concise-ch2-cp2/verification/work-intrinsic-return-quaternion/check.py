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
    prior=json.load(gzip.open(BASE/'projection-audit.json.gz'))
    extra=json.load(open(BASE/'paired-extra.json'))
    inherited={r[0] for r in prior['entries'] if r[2]=='theorem'}|set(extra['pairs'])
    require(checked_input()==(ROOT/'replay-input.txt').read_text(),'Changed replay program')
    log=(ROOT/'replay.log').read_text().splitlines()
    require(log==["'"+n+"' does not depend on any axioms" for n in local]+[
        'Corrupted proof rejected',
        'Verified '+str(len(members))+' paired memberships under rf_solution for all n and m'],
        'Axiom, negative control or recording evidence incomplete')
    require(d['trust']==0 and len(entries)==len(d['entries'])==11186,'Replay scope')
    require(len(set(d['generated']))==len(d['generated'])==106 and
            set(d['generated']).isdisjoint(entries),'Unexpected additional recursors')
    require(members=={n for n,r in entries.items() if r[2]=='theorem'} and
            len(d['members'])==len(members)==8623,'Proof coverage')
    require(len(inherited)==8401 and inherited<=members,'Prior names missing')
    require(len(own)==233 and len(members&own)==202,'Extension coverage')
    require(len(modules())==37 and len(local)==290,'Module inventory')
    require(members-inherited-own=={n for n in members if
            n.startswith('Concise.TransverseLab.Skew.') or n=='Concise.Hamilton.division._proof_1'},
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
    for k in ['basis','beforeCycle','arithmetic','reflection','equivalence','measurements','recovery','geometry','growth','tables']:
        require(sets[k]<=sets['direct'],k)
    require(not any('Concise.'+p in n for n in sets['direct'] for p in
            ['FieldModel.','ClaudeModel.','Hamilton.','ThirdLab.']),'Model used by abstract proof')
    require(not any('TransverseLab' in n for n in sets['recovery']),'Skew interface used by recovery')
    require(NS+'pmx_datum' in sets['recovery'] and NS+'pmx_inhabited' not in sets['recovery'],'Recovery input')
    for k in ['basis','reflection','equivalence','beforeCycle','arithmetic','geometry']:
        require(not {'Nat','Bool'}&sets[k],k)
    for k in ['beforeCycle','arithmetic','geometry','measurements','trial','growth','tables']:
        require(not {'rf_solution','fold_record','Dual'} & {n.split('.')[-1] for n in sets[k]},k)
    for k in ['trial','growth','tables']:
        require(not {'pmx_datum','cpx_datum','rs_test','uc_process','gr_return','ex_joint'} &
            {n.split('.')[-1] for n in sets[k]},'Cyclic dependency '+k)
    for k in ['inhabited','independence']:
        require(any('Concise.FieldModel.' in n for n in sets[k]),'Missing concrete witness')
    basis=sets['basis']
    definitions={n for n in basis if n.startswith('Concise.')}
    require(len(definitions)==17 and len(basis)==30 and basis.isdisjoint(members) and
            all(entries[n][2]=='definition' for n in definitions),'Unexpected datum')
    require(sha(BASE/'coherence-history.json')=='433f8caf16841e4ed6e759955a36368d878804f4468d339916f25e7510abdcf3',
            'Changed historical ledger')
    print('Checked',len(entries),'submitted declarations +',len(d['generated']),'recursors,',
          len(members),'theorems including',len(inherited),'prior proofs')
    return entries,members,sets,local,own

def documents(e,members,sets,local,own):
    labels={
        'basis':'Formal datum',
        'reflection':'Reflection of equal readings',
        'equivalence':'Equivalence of input tests',
        'beforeCycle':'Chart and exact meaning of the cycle',
        'arithmetic':'Scalar recovery',
        'measurements':'Signed Gram measurements',
        'recovery':'Full recovery from the datum',
        'inhabited':'Existence of a solution',
        'geometry':'Skew planes and the commutativity criterion',
        'growth':'History and new positive contacts',
        'tables':'Finite induced subtables',
        'division':'Construction of the quaternion algebra',
        'trial':'Two explicit skew-adjoint turns',
        'independence':'Growth and failure of the cyclic condition',
        'newproofs':'All 233 new named roots',
        'direct':'Abstract roots and conditional models'}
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
      'The arithmetic and geometry groups contain neither Nat nor Bool. The signed Gram formulas use a Boolean for the choice of sign. The full recovery uses natural numbers for paths and recording depths. The Skew interface belongs to the model comparison and is absent from full recovery.','',
      '## What enters the datum','',
      'The project definitions below are all the project constants in the type and body of pmx_datum, including their transitive dependencies. The last column lists the project names used directly.','',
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
        'The 202 named theorems and 31 other declarations in the new modules are listed here. Namespaces are shortened for display. The [complete graph](audit.json.gz) retains the original types and edges, including all predecessors and generated helpers.','']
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
    return {'scopes.md':'\n'.join(scope)+'\n','inventory.md':'\n'.join(inventory)+'\n'}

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
