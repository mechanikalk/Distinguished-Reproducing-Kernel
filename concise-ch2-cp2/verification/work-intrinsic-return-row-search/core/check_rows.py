"""Check source wiring and the arithmetic examples without a compiler or a shell."""
import argparse
from collections import Counter
import re
from prepare import HERE, C, PROJECT, require, sha, inventory, declarations
from row_imports import modules, reachable
import prepare_cubic
import face_check
import cubic_check
import step_check


def excerpt(module,lo,hi):
    return '\n'.join((C/(module+'.lean')).read_text().splitlines()[lo-1:hi])


def check(write=False):
    files={p.stem:p.read_text() for p in sorted(HERE.glob('*.lean'))}
    require(prepare_cubic.source()==files['CubicData'],'cubic source')
    require(excerpt('CubicCheckerCore',21,107) in files['ExactChecker'],'original checker')
    require(excerpt('CubicCheckerBridge',24,38) in files['Certificate'],'translations')
    own={k:v for k,v in files.items() if k not in ('SearchCore','Contact')}
    rows=inventory(own)
    names=set()
    kinds=Counter()
    for name,source in files.items():
        require(not re.search(r'\b(axiom|sorry|admit|unsafe|partial|extern|native_decide|propext|funext|classical|noncomputable|implemented_by|sorryAx|Quot|Classical)\b',source),name)
        defs=declarations(source)
        require(not names.intersection(defs),'duplicate declarations')
        names.update(defs)
        if name in own:kinds.update(t[1] for t in defs.values())
    graph=modules()
    # The comparison with the archive concerns the proof search only. These
    # source digests measure dependencies and do not certify theorem bodies.
    header='module\tproject_modules\ttop_level_imports\ttoolchain_roots\tclosure_sha256'
    summary=[header]
    for name in files:
        deps=reachable(graph,name)
        imported=sorted(deps.intersection(graph))
        external=sorted(deps-set(graph))
        require(all(d.split('.')[0] in {'Init','Lean'} for d in external),name)
        require(not any(d.startswith(('Mathlib','Drk.','Batteries')) for d in deps),name)
        if name in ('ExactChecker','Certificate','CubicData','SearchCore'):
            require(external==['Init'] and set(imported)<=set(files),name+' has nonlocal imports')
        h=sha('\n'.join(n+'\t'+graph[n][0]+'\t'+graph[n][1] for n in imported).encode())
        summary.append('\t'.join([name,str(len(imported)),' '.join(graph[name][2]),' '.join(external),h]))
    # Spot mismatches between the symbols used here and upstream source spellings.
    needed={
        'ReturnOrderNumerals':'rnum_cover rnum_faithful rnum_same rnum_total rnum_add_iff rnum_mul_iff',
        'ReturnArithmeticTables':'au_pair au_criterion',
        'ReturnArithmeticNegation':'an_map an_flip',
        'ReturnArithmeticRegister':'au_both',
        'ReturnOrderReading':'rbit_both',
        'RowAreaReturn':'rax_register rax_input rax_solution_iff',
        'CoordLiteral':'ce_rows',
        'ReturnArithmeticModels':'au_exists',
    }
    example=reachable(graph,'RowExample')
    for module,words in needed.items():
        require(module in example,'missing '+module)
        source=(PROJECT/graph[module][0]).read_text()
        for word in words.split():
            require(re.search(r'^theorem '+word+r'\b',source,re.M),'upstream symbol '+word)
    for short,source in [('row-inventory.tsv',rows),('imports.tsv','\n'.join(summary)+'\n')]:
        path=HERE/short
        if write:path.write_text(source)
        require(path.read_text()==source,short+' differs from source')
    print('Additional row declarations',dict(kinds),'total',sum(kinds.values()))
    print('All',len(names),'explicit local declarations have audit commands. Original module graph pending.')
    print('Source closure of RowExample:',len(example.intersection(graph)),'project modules.')
    face_check.run()
    cubic_check.run()
    step_check.run()


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--write',action='store_true')
    check(ap.parse_args().write)
