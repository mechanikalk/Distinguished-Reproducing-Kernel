#!/usr/bin/env python3
"""Read-only declaration and deduplication audit for the fourth reduced-source pass.

No Lean elaboration or build is performed. Changed blocks must match exact,
narrow transformations of declarations verified in the original source and in
the pass-three inventory. This is deliberately not an unchecked name allowlist.
"""
from pathlib import Path
from collections import Counter
import argparse
import hashlib
import json
import re
import sys

def strip_comments(s):
    # Keep line numbers and string contents; erase only Lean comments.
    out=[]; i=0; depth=0; in_string=False
    while i<len(s):
        if depth:
            if s[i:i+2]=='/-':depth+=1;out.extend('  ');i+=2
            elif s[i:i+2]=='-/':depth-=1;out.extend('  ');i+=2
            else:out.append('\n' if s[i]=='\n' else ' ');i+=1
        elif in_string:
            out.append(s[i])
            if s[i]=='\\' and i+1<len(s):out.append(s[i+1]);i+=2
            elif s[i]=='"':in_string=False;i+=1
            else:i+=1
        elif s[i:i+2]=='/-':depth=1;out.extend('  ');i+=2
        elif s[i:i+2]=='--':
            j=s.find('\n',i);j=len(s) if j<0 else j
            out.extend(' '*(j-i));i=j
        else:
            if s[i]=='"':in_string=True
            out.append(s[i]);i+=1
    if depth:raise ValueError('Unterminated Lean block comment')
    return ''.join(out)

ATTR=r'(?:@\[[^\n]*\]\s*)?'
MOD=r'(?:(?:private|noncomputable|local|protected|unsafe|partial)\s+)*'
DK=r'(?:def|abbrev|theorem|lemma|structure|class|inductive|instance|opaque)'
DECL=re.compile(r'^'+ATTR+MOD+r'(?P<kind>'+DK+r')\s*(?P<rest>[^\n]*)')
BOUND=re.compile(r'(?m)^(?:'+ATTR+MOD+DK+r'\b|namespace\b|section\b|end\b|variable\b|variables\b|universe\b|universes\b|open\b|set_option\b|include\b|omit\b|attribute\b|import\b|local notation\b|notation\b|local infix\b|infix\b|syntax\b|macro\b|elab\b|run_cmd\b|#(?:check|print|eval)\b)')

def parse(s):
    raw=strip_comments(s); starts=list(BOUND.finditer(raw)); result=[]; stack=[]
    for ix,m in enumerate(starts):
        end=starts[ix+1].start() if ix+1<len(starts) else len(raw)
        text=raw[m.start():end];line=raw.count('\n',0,m.start())+1
        head=text.strip().splitlines()[0] if text.strip() else ''
        if head.startswith('namespace '):
            name=head[len('namespace '):].split()[0]
            stack.append(('namespace',name));continue
        if head=='section' or head.startswith('section '):stack.append(('section',''));continue
        if head=='end' or head.startswith('end '):
            if stack:stack.pop()
            continue
        d=DECL.match(text)
        if not d:continue
        rest=d.group('rest');kind=d.group('kind');nm=None
        if kind!='instance' or (rest and rest[0] not in ':({['):
            cand=re.match(r'([^\s(:{\[]+)',rest)
            if cand:nm=cand.group(1)
        ns='.'.join(v for k,v in stack if k=='namespace')
        q=(ns+'.'+nm) if nm else None
        normalized=' '.join(text.split())
        result.append({'kind':kind,'name':nm,'qualified_name':q,'line':line,'end_line':raw.count('\n',0,end)+1,
                       'normalized':normalized})
    return result


def sha(value):
    return hashlib.sha256(value if isinstance(value, bytes) else value.encode()).hexdigest()


def statement(block):
    """Keep all structure fields; otherwise stop at a top-level RHS delimiter."""
    if DECL.match(block)['kind'] in ('structure', 'class', 'inductive'):
        return block
    depth = 0
    quoted = False
    i = 0
    while i < len(block):
        c = block[i]
        if quoted:
            if c == '\\':
                i += 2
                continue
            if c == '"':
                quoted = False
        elif c == '"':
            quoted = True
        elif c in '([{⟨':
            depth += 1
        elif c in ')]}⟩':
            depth -= 1
        elif depth == 0 and (block[i:i+2] == ':=' or block[i:i+7] == ' where '):
            return block[:i].rstrip()
        i += 1
    return block


def public(block):
    if not block.startswith('private theorem '):
        raise ValueError('Expected an originally private theorem')
    return block[len('private '):]


def replace_exact(block, before, after, count=1):
    if block.count(before) != count:
        raise ValueError(f'Expected {count} occurrences of {before!r}, got {block.count(before)}')
    return block.replace(before, after)


def token_replace(block, before, after):
    return re.sub(r'(?<![\w.])' + re.escape(before) + r'(?![\w\'])', after, block)


PREFIX = 'Drk.FPL.'
AS = PREFIX + 'ActualSuccessorCovariance.'
GR = PREFIX + 'GlobalReturnSuccessor.'
RS = PREFIX + 'ReproductiveSpecificationSymmetry.'
KS = PREFIX + 'KernelSectionTransport.'
SG = PREFIX + 'SelectedGeneratorIdentification.'
CH = PREFIX + 'CompactReproductiveHilbert.'
CS = PREFIX + 'CommutatorSelection.'

# These are checked transformations of complete source blocks, not exemptions.
CHANGES = {
    GR + 'state_ext': (AS + 'state_ext', 'moved_helper', public,
        'Move to the State-defining namespace and expose the original proof.'),
    KS + 'unitary_normSq': (AS + 'unitary_normSq', 'moved_helper',
        lambda s: replace_exact(public(s), '(z : Vec)', '(z : Fin 2 → ℂ)'),
        'Move to kernel transport, expose the proof, and expand the verified Vec abbreviation.'),
    GR + 'sectionTransport_inverse': (GR + 'sectionTransport_inverse', 'visibility_change', public,
        'Expose the original general inverse theorem for compact specialization.'),
    GR + 'quarter_first': (GR + 'quarter_first', 'consumer_replacement',
        lambda s: replace_exact(s, 'pair_apply', 'pairBlock_mulVec'),
        'Replace the duplicate pair-action rewrite with the existing general theorem.'),
    GR + 'quarter_second': (GR + 'quarter_second', 'consumer_replacement',
        lambda s: replace_exact(s, 'pair_apply', 'pairBlock_mulVec'),
        'Replace the duplicate pair-action rewrite with the existing general theorem.'),
    SG + 'recoveredPhase_norm': (SG + 'recoveredPhase_norm', 'consumer_replacement',
        lambda s: replace_exact(s, '(unitary_normSq _ hunit u)',
            '(KernelSectionTransport.unitary_normSq _ hunit u)'),
        'Qualify the call to the shared norm-preservation theorem.'),
    CH + 'carrierEquiv': (CH + 'carrierEquiv', 'consumer_replacement',
        lambda s: replace_exact(s, 'transport_inverse U',
            'GlobalReturnSuccessor.sectionTransport_inverse true U', count=2),
        'Use the general inverse theorem at compact = true in both inverse laws.'),
}
REMOVED = {AS+'state_ext', RS+'state_ext', AS+'unitary_normSq',
           SG+'unitary_normSq', CH+'transport_inverse', GR+'pair_apply'}
ADDED = {GR+'state_ext', KS+'unitary_normSq'}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    package = Path(__file__).resolve().parents[1]
    parser.add_argument('--source', type=Path, default=package/'source')
    parser.add_argument('--original-root', type=Path,
                        default=Path('/Users/socrates/projects/physics/fpl/v2'))
    args = parser.parse_args()
    copyroot, originalroot = args.source.resolve(), args.original_root.resolve()
    audit = Path(__file__).resolve().parent
    req_path = audit/'required-names-pass4.json'
    if not req_path.exists():
        parser.error('required-names-pass4.json must be generated from the final compiled source first')
    req = set(json.loads(req_path.read_text()))
    records = json.loads((audit/'constant-dependencies-pass1-full.json').read_text())
    baseline_path = audit/'declaration-preservation-pass3.json'
    baseline = json.loads(baseline_path.read_text())
    baseline_context_path = audit/'deduplication-baseline-pass3.json'
    baseline_context = json.loads(baseline_context_path.read_text())
    original_manifest = json.loads((package/'original-source-manifest.json').read_text())
    failures = []

    def check(condition, message):
        if not condition:
            failures.append(message)
        return condition

    # Detect any change to all 797 original source files, including files outside
    # the retained module subset. The audit never writes to the original root.
    original_hash_failures = []
    for rel, entry in original_manifest.items():
        p = originalroot/rel
        if not p.is_file() or sha(p.read_bytes()) != entry['sha256']:
            original_hash_failures.append(rel)
    check(not original_hash_failures, 'Original source manifest hash verification failed')

    original_by_path, original_by_name, baseline_by_name = {}, {}, {}
    baseline_hashes = {}
    for module in baseline['modules']:
        rel = module['path']
        raw = (originalroot/rel).read_text()
        check(sha(raw) == module['original_sha256'], f'Original module hash changed: {rel}')
        old = parse(raw)
        original_by_path[rel] = old
        for d in old:
            if d['qualified_name']:
                original_by_name[d['qualified_name']] = {**d, 'path': rel, 'module': module['module']}
        for d in module['declarations']:
            matches = [x for x in old if x['qualified_name'] == d['qualified_name']
                       and sha(x['normalized']) == d['normalized_sha256']]
            check(bool(matches), f'Pass-three baseline not found exactly in original: {rel}:{d["line"]}')
            baseline_hashes[(rel, d['qualified_name'], d['normalized_sha256'])] = d
            if d['qualified_name']:
                baseline_by_name[d['qualified_name']] = d
    check(baseline['declaration_count'] == 437, 'Unexpected pass-three declaration count')
    check(baseline['mismatch_count'] == 0, 'Pass-three baseline had mismatches')
    check(len(baseline_hashes) == 437, 'Pass-three declaration inventory is not unique')

    # The one permitted type spelling change is justified by the unchanged alias.
    alias = original_by_name[GR+'Vec']
    check(alias['normalized'] == 'abbrev Vec := Fin 2 → ℂ', 'Unexpected original Vec definition')
    support = {d['qualified_name']: d['retention_reason'] for d in baseline['not_in_compiled_dependency']
               if d['retention_category'] == 'elaboration_support'}
    check(len(support) == 6, 'Expected the six original elaboration-support classifications')

    allmods, mismatches, unrequired, current_by_name, current_entries = [], [], [], {}, {}
    seen_changes, exact_count, verified_count, body_same_count = set(), 0, 0, 0
    classifications = Counter()
    source_rebindings = []
    for p in sorted((copyroot/'Drk').rglob('*.lean')):
        rel = p.relative_to(copyroot).as_posix()
        module = str(Path(rel).with_suffix('')).replace('/', '.')
        ctext = p.read_text()
        old = original_by_path.get(rel, [])
        entries = []
        for d in parse(ctext):
            q = d['qualified_name']
            if q:
                current_by_name[q] = {**d, 'path': rel, 'module': module}
            matches = [x for x in old if x['qualified_name'] == q and x['normalized'] == d['normalized']]
            e = {k:v for k,v in d.items() if k != 'normalized'}
            e.update(normalized_sha256=sha(d['normalized']), statement_sha256=sha(statement(d['normalized'])),
                     original_matches=[{'path':rel,'line':x['line'],'end_line':x['end_line']} for x in matches])
            expected, origin, category = None, None, 'unexpected_change'
            if matches:
                origin, expected = matches[0], matches[0]['normalized']
                category = 'exact_original'
                exact_count += 1
                check((rel, q, e['normalized_sha256']) in baseline_hashes,
                      f'Exact original declaration was not retained in pass three: {q or rel}')
            elif q in CHANGES:
                origin_q, category, transform, explanation = CHANGES[q]
                origin = original_by_name[origin_q]
                check(origin_q in baseline_by_name, f'Transformed origin missing in baseline: {origin_q}')
                expected = transform(origin['normalized'])
                seen_changes.add(q)
                e.update(original_matches=[{'path':origin['path'],'line':origin['line'],'end_line':origin['end_line']}],
                         original_qualified_name=origin_q, transformation=explanation,
                         expected_transformed_sha256=sha(expected))
            verified = expected == d['normalized']
            # Checking the whole transformed block also constrains every proof edit.
            statement_ok = bool(origin) and statement(expected) == statement(d['normalized'])
            if category == 'consumer_replacement' and origin:
                statement_ok = statement_ok and statement(origin['normalized']) == statement(d['normalized'])
            original_body = origin['normalized'][len(statement(origin['normalized'])):] if origin else None
            current_body = d['normalized'][len(statement(d['normalized'])):]
            body_same = original_body == current_body
            e.update(preservation=('exact_after_comment_and_whitespace_normalization' if category == 'exact_original'
                                   else 'verified_'+category if verified and statement_ok else 'mismatch_requires_review'),
                     preservation_category=category, statement_preserved=statement_ok,
                     body_unchanged_after_normalization=body_same,
                     compiled_dependency=False)
            if verified and statement_ok:
                verified_count += 1
                classifications[category] += 1
            else:
                mismatches.append({'module':module, **e})
            body_same_count += body_same

            kernel_names = [x for x in req if q and (x == q or x.endswith('.'+q) or x.startswith(q+'.'))]
            if q is None:
                matched_ranges = [(x['line'], x['end_line']) for x in matches]
                for r in records:
                    ran = r.get('range')
                    if r['module'] == module and r['name'] in req and ran and any(a <= ran['start'] < b for a,b in matched_ranges):
                        kernel_names.append(r['name'])
            e['compiled_dependency'] = bool(kernel_names)
            e['matched_required_names'] = sorted(set(kernel_names))
            if kernel_names:
                e['retention_category'] = 'compiled_proof_dependency'
            elif q in support and category == 'exact_original':
                e['retention_category'] = 'elaboration_support'
                e['retention_reason'] = support[q]
            else:
                e['retention_category'] = 'requires_review'
                e['retention_reason'] = 'Not in the final dependency closure or original six elaboration helpers.'
            if not kernel_names:
                unrequired.append({'module':module, **e})

            # Exact source text can still resolve a formerly private helper to the
            # shared public helper. Record that fact without calling it a body edit.
            rebindings = []
            for consumer_ns, token, destination in [
                (AS, 'unitary_normSq', KS+'unitary_normSq'),
                (AS, 'state_ext', GR+'state_ext'),
                (RS, 'state_ext', GR+'state_ext'),
                (GR, 'sectionTransport_inverse', GR+'sectionTransport_inverse'),
            ]:
                if category == 'exact_original' and q and q.startswith(consumer_ns) and re.search(r'\b'+token+r'\b', current_body):
                    rebindings.append({'source_token':token, 'shared_public_declaration':destination})
            if rebindings:
                e['shared_helper_resolution'] = rebindings
                source_rebindings.append({'module':module,'qualified_name':q,'references':rebindings})
            entries.append(e)
            if q:
                current_entries[q] = e
        allmods.append({'module':module,'path':rel,'original_sha256':sha((originalroot/rel).read_bytes()),
                        'copy_sha256':sha(ctext),'declarations':entries})

    check(seen_changes == set(CHANGES), 'The seven expected changed declaration blocks were not all found')
    check(set(baseline_by_name) - set(current_by_name) == REMOVED, 'Unexpected removed named declarations')
    check(set(current_by_name) - set(baseline_by_name) == ADDED, 'Unexpected added named declarations')
    check(current_by_name[GR+'Vec']['normalized'] == alias['normalized'], 'Current Vec abbreviation changed')
    total = sum(len(m['declarations']) for m in allmods)
    check(total == 433, 'Expected exactly 433 retained declaration blocks')
    check(len(allmods) == baseline['module_count'] == 54, 'Retained module set/count changed')
    check({m['path'] for m in allmods} == {m['path'] for m in baseline['modules']}, 'Retained module paths changed')
    check(not mismatches, 'Unexpected declaration block changes')
    check({d['qualified_name'] for d in unrequired} == set(support), 'The final elaboration-support set changed')

    def original(q):
        return original_by_name[q]['normalized']

    def current(q):
        return current_by_name[q]['normalized']

    def reference(q, historical=False):
        d = original_by_name[q] if historical else current_by_name[q]
        return {'qualified_name':q,'path':d['path'],'line':d['line'],'end_line':d['end_line'],
                'normalized_sha256':sha(d['normalized']), 'statement_sha256':sha(statement(d['normalized']))}

    # Compare duplicate statements under explicit alpha-renaming, alias expansion,
    # or specialization. These do not infer Lean definitional equality generally.
    state_duplicate = token_replace(public(original(RS+'state_ext')), 'hd', 'hu')
    state_equal = state_duplicate == current(GR+'state_ext')
    check(state_equal, 'Duplicate state equality proof is not the expected alpha-renaming')
    norm_duplicate = token_replace(public(original(SG+'unitary_normSq')), 'u', 'z')
    norm_duplicate = replace_exact(norm_duplicate, 'KernelSectionTransport.overlap_adjoint', 'overlap_adjoint')
    norm_equal = norm_duplicate == current(KS+'unitary_normSq')
    check(norm_equal, 'Duplicate norm proof is not the expected alpha-renaming/qualification change')
    inverse_general = statement(current(GR+'sectionTransport_inverse'))
    inverse_specialized = replace_exact(inverse_general, ' (compact : Bool)', '')
    inverse_specialized = token_replace(inverse_specialized, 'compact', 'true')
    inverse_specialized = replace_exact(inverse_specialized, 'sectionTransport_inverse', 'transport_inverse')
    inverse_equal = inverse_specialized == statement(public(original(CH+'transport_inverse')))
    check(inverse_equal, 'Compact inverse statement is not the exact true specialization')
    pair_general = statement(current(CS+'pairBlock_mulVec'))
    pair_specialized = token_replace(token_replace(token_replace(pair_general, 'n', 'Fin 2'), 'x', 'w'), 'j', 'i')
    pair_specialized = replace_exact(pair_specialized, 'pairBlock_mulVec', 'pair_apply')
    pair_original = token_replace(statement(public(original(GR+'pair_apply'))), 'Vec', 'Fin 2 → ℂ')
    pair_equal = pair_specialized == pair_original
    check(pair_equal, 'Pair action statement is not the existing theorem specialized at Fin 2')

    groups = []
    for group_id, sources, destination, equivalent, evidence in [
        ('state_ext', [AS+'state_ext',RS+'state_ext'], GR+'state_ext', state_equal,
         'Both complete proofs match the destination after private removal and hd-to-hu alpha-renaming in the second copy.'),
        ('unitary_normSq', [AS+'unitary_normSq',SG+'unitary_normSq'], KS+'unitary_normSq', norm_equal,
         'Both complete proofs match after private removal, verified Vec expansion, u-to-z alpha-renaming, and overlap_adjoint qualification normalization.'),
        ('sectionTransport_inverse', [GR+'sectionTransport_inverse',CH+'transport_inverse'], GR+'sectionTransport_inverse', inverse_equal,
         'The general proof is unchanged apart from visibility; its compact=true statement exactly matches the removed compact theorem. The two original proof bodies differ.'),
        ('pairBlock_mulVec', [GR+'pair_apply',CS+'pairBlock_mulVec'], CS+'pairBlock_mulVec', pair_equal,
         'The existing general theorem is unchanged; its n=Fin 2 statement matches the removed lemma after binder alpha-renaming and Vec expansion. The two original proof bodies differ.'),
    ]:
        groups.append({'id':group_id, 'original_sources':[reference(q,True) for q in sources],
                       'retained_destination':reference(destination), 'before_declaration_count':2,
                       'after_declaration_count':1, 'declarations_removed_net':1,
                       'statement_equivalence_verified':equivalent, 'evidence':evidence})

    changed_modules = [m['module'] for m in allmods if m['copy_sha256'] != next(b['copy_sha256'] for b in baseline['modules'] if b['path']==m['path'])]
    check(len(changed_modules) == 6, 'Expected six source modules changed from pass three')
    structured = [d for m in allmods for d in m['declarations'] if d['kind'] in ('structure','class','inductive')]
    check(all(d['preservation_category'] == 'exact_original' for d in structured), 'Complete structure/inductive blocks changed')
    check(len(structured) == baseline['structure_class_inductive_count'] == 5, 'Complete structure/inductive count changed')
    # The historical context hashes are captured from the preserved pass-three
    # archive. The root list and check module must be byte-identical to that copy.
    claims_path = copyroot/'paper-claims.json'
    claims = json.loads(claims_path.read_text())
    check(sha(claims_path.read_bytes()) == baseline_context['paper_claims_sha256'], 'Paper claim metadata changed')
    roots = claims['root_declarations']
    check(roots == baseline_context['root_declarations'] and len(roots) == 38, 'Paper root set changed')
    root_statements = []
    for q in roots:
        same = q in current_by_name and q in baseline_by_name and statement(current(q)) == statement(original(q))
        check(same, f'Paper root statement changed: {q}')
        root_statements.append({'qualified_name':q,'statement_unchanged':same,
                                'statement_sha256':sha(statement(current(q))) if q in current_by_name else None})
    check_module = copyroot/baseline_context['check_module']
    check_module_sha = sha(check_module.read_bytes())
    check_unchanged = check_module_sha == baseline_context['check_module_sha256']
    check(check_unchanged, 'Paper check module changed from pass three')
    current_lean = {p.relative_to(copyroot).as_posix():p for p in copyroot.rglob('*.lean') if '.lake' not in p.parts}
    check(set(current_lean) == set(baseline_context['lean_file_imports_sha256']), 'Source Lean file set changed')
    import_mismatches = [name for name,p in current_lean.items()
                         if sha('\n'.join(line for line in p.read_text().splitlines() if line.startswith('import ')))
                         != baseline_context['lean_file_imports_sha256'].get(name)]
    check(not import_mismatches, 'Direct import lines changed from pass three')
    status = 'passed' if not failures else 'failed'
    common = {'date':'2026-10-23','status':status,'reduction_pass':4,'lean_build_performed':False,
              'baseline_inventory':'audit/declaration-preservation-pass3.json','baseline_inventory_sha256':sha(baseline_path.read_bytes()),
              'baseline_context':'audit/deduplication-baseline-pass3.json','baseline_context_sha256':sha(baseline_context_path.read_bytes()),
              'final_required_names':'audit/required-names-pass4.json','final_required_names_sha256':sha(req_path.read_bytes()),
              'original_source_files_checked':len(original_manifest),'original_source_hash_mismatches':original_hash_failures,
              'root_statement_count':len(root_statements),'root_statements_unchanged':all(r['statement_unchanged'] for r in root_statements),
              'unchanged_check_module':{'path':baseline_context['check_module'],'sha256':check_module_sha,'unchanged':check_unchanged},
              'lean_source_file_count':len(current_lean),'direct_import_hash_mismatches':import_mismatches,
              'failures':failures}
    result = {'schema':2, **common, 'scope':'read-only comparison of original, pass-three, and final pass-four declaration blocks',
              'original_root':str(originalroot),'copy_root':str(copyroot),
              'method':'Preserve the nested-comment-aware source parser and complete structure blocks. Verify the pass-three inventory against original declaration hashes and verify every original source-file hash. Require exact original blocks or exact stated whole-block transformations; separately compare statement prefixes. Compare final names and private suffixes to the supplied pass-four compiled dependency inventory. No Lean build is performed.',
              'limitations':['This source audit does not replace the final Lean build, validate imported elaboration context, or independently verify freshness of the supplied compiled dependency inventory.',
                            'Statement comparison is textual after the explicitly recorded transformations, alpha-renamings, abbreviation expansion, and specializations; it is not a general kernel equivalence check.',
                            'Namespace/section/universe/variable setup is not a declaration block. The moved helpers and changed private-name resolution require the separate final elaboration.',
                            'Generated declarations are covered by the complete source declaration and the separate compiled dependency inventory.',
                            'Four consumer proof bodies change. Exact-source consumers can also resolve shared public helpers instead of former private copies.'],
              'module_count':len(allmods),'declaration_count':total,'anonymous_instances':sum(d['qualified_name'] is None for m in allmods for d in m['declarations']),
              'structure_class_inductive_count':len(structured),'matched_count':exact_count,'exact_original_count':exact_count,
              'verified_count':verified_count,'mismatch_count':len(mismatches),
              'moved_helper_count':classifications['moved_helper'],'visibility_change_count':classifications['visibility_change'],
              'consumer_replacement_count':classifications['consumer_replacement'],
              'statement_preserved_count':sum(d['statement_preserved'] for m in allmods for d in m['declarations']),
              'body_unchanged_count':body_same_count,'body_changed_count':total-body_same_count,
              'semantic_rebinding_count':len(source_rebindings),'shared_helper_resolution':source_rebindings,
              'not_in_compiled_dependency_count':len(unrequired),
              'elaboration_support_count':sum(d['retention_category']=='elaboration_support' for d in unrequired),
              'unused_wrapper_count':0,'unclassified_count':sum(d['retention_category']=='requires_review' for d in unrequired),
              'mismatches':mismatches,'not_in_compiled_dependency':unrequired,'root_statements':root_statements,'modules':allmods}
    dedup = {'schema':1, **common, 'before_declaration_count':baseline['declaration_count'],
             'after_declaration_count':total,'net_declaration_reduction':baseline['declaration_count']-total,
             'deduplication_group_count':len(groups),'groups':groups,'changed_source_modules':changed_modules,
             'removed_named_declarations':sorted(REMOVED),'added_shared_declarations':sorted(ADDED),
             'before_Drk_lines':baseline_context['before_Drk_lines'],'after_Drk_lines':sum(len(p.read_text().splitlines()) for p in (copyroot/'Drk').rglob('*.lean')),
             'exact_original_count':exact_count,'verified_count':verified_count,
             'moved_helper_count':classifications['moved_helper'],'visibility_change_count':classifications['visibility_change'],
             'consumer_replacement_count':classifications['consumer_replacement'],
             'body_changed_count':total-body_same_count,'semantic_rebinding_count':len(source_rebindings),
             'statement_preserved_count':result['statement_preserved_count'],
             'complete_structure_blocks_preserved':len(structured), 'elaboration_support_count':result['elaboration_support_count'],
             'evidence_scope':'Source-level audit only. Final elaboration, axiom reports, and kernel dependency evidence are separate artifacts.'}
    for name, data in [('declaration-preservation-pass4.json',result),('deduplication-pass4.json',dedup)]:
        (audit/name).write_text(json.dumps(data,indent=2,ensure_ascii=False)+'\n')
    print(json.dumps({k:result[k] for k in ['status','module_count','declaration_count','matched_count','verified_count','mismatch_count',
                                           'moved_helper_count','visibility_change_count','consumer_replacement_count','body_changed_count',
                                           'semantic_rebinding_count','elaboration_support_count','unclassified_count']},indent=2))
    for failure in failures:
        print('FAIL:',failure)
    for d in mismatches:
        print('MISMATCH:',d['module'],d['name'],d['line'])
    return 0 if status == 'passed' else 1


if __name__ == '__main__':
    sys.exit(main())

