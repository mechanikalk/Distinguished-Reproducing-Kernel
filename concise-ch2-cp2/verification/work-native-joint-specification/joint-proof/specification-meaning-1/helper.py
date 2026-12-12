"""Build complete joint semantics against bound computational and semantic inputs."""
from pathlib import Path
import hashlib, json, os, re, subprocess, sys, time
D = Path(__file__).resolve().parent
J = D.parent
R = J.parents[1]
S = R / 'verification/native-finite-expansion-canonical-checkpoint/candidate'
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
module, attempt = sys.argv[1:]
assert re.fullmatch(r'NativeJoint[A-Za-z]+', module)
assert re.fullmatch(r'[A-Za-z0-9-]+', attempt)
B = D / attempt
B.mkdir()
source = D / (module + '.lean')
artifact = source.with_suffix('.olean')
folders = [D, J / 'boolean-checker', J / 'certificates', J / 'finite', J / 'rules', J / 'normalization',
           J / 'algebra', J / 'extensions', J / 'logic', J / 'elaboration', J, S]
existence = 'NativeJointOutputExistenceProbe' if 'import NativeJointOutputExistenceProbe' in source.read_text() else 'NativeJointOutputExistenceCertificate'
groups = {
    D: ['NativeJointOutputUniquenessCertificate', 'NativeJointRelationUniquenessCertificate'],
    J: ['NativeJointSyntax', 'NativeJointSentence'],
    J / 'boolean-checker': ['NativeJointBooleanChecker', 'NativeJointBooleanCheckerSoundness'],
    J / 'algebra': ['NativeJointScalarReflectionCore'],
    J / 'finite': ['NativeJointFiniteRules', 'NativeJointFiniteInference'],
    J / 'certificates': ['NativeJointCompanionCertificate', 'NativeJointAdjointCertificate',
                         'NativeJointFiniteAdjointCertificate', 'NativeJointCertificateBuilders', existence],
    J / 'rules': ['NativeJointCombinedCore'],
    J / 'normalization': ['NativeJointReduction', 'NativeJointNormalization',
                          'NativeJointNormalizationInference', 'NativeJointRuleUnion'],
    J / 'extensions': ['NativeJointExtensible', 'NativeJointExtensibleChecker', 'NativeJointComputationInference'],
    J / 'logic': ['NativeJointSubstitution', 'NativeJointDerivation', 'NativeJointDecidable', 'NativeJointComputationRules'],
    J / 'elaboration': ['NativeJointElaboration', 'NativeJointTypedMeaning'],
    S / 'Concise': ['NativeGeometryCore', 'NativeIdealCore', 'NativeEqualityCore']}

groups[D] += ['NativeJointSpecificationCertificate']
groups[J / 'certificates'] += ['NativeJointAdjointCertificateMeaning', 'NativeJointFiniteAdjointCertificateMeaning']
groups[J / 'rules'] += ['NativeJointComplexRules']
groups[J / 'algebra'] += ['NativeJointScalarReflectionSemantics']
groups[J / 'elaboration'] += ['NativeJointElaborationCorrect', 'NativeJointCheckedMeaning',
    'NativeJointSentenceMeaning', 'NativeJointSentenceEquivalence', 'NativeJointSentenceStaged',
    'NativeJointGenericSentence', 'NativeJointSentenceReduction', 'NativeJointSentenceSpecification']
groups[J / 'model'] = ['NativeJointSourceModel', 'NativeJointRelationModel']
groups[J / 'rows'] = ['NativeSectionRows']
model_path = (J / 'model/LEAN_PATH').read_text().strip()
assert '/physics/fpl/v2' not in model_path
folders.extend(Path(x) for x in model_path.split(':'))

groups[J / 'proof-expansion'] = ['NativeJointSpecificationLiteral']
folders.insert(1, J / 'proof-expansion')

groups[D] += ['NativeJointSpecificationStructuralAccepted']
groups[J / 'boolean-checker'] += ['NativeJointBooleanCheckerEquivalence']
groups[J / 'structural-checker'] = ['NativeJointStructuralEquality', 'NativeJointStructuralEqualityCorrect', 'NativeJointStructuralChecker', 'NativeJointStructuralCheckerCorrect']
folders.insert(1, J / 'structural-checker')


groups[J / 'compositional-checker'] = ['NativeJointStructuralComposition', 'NativeJointStructuralCompositionMore']
folders.insert(1, J / 'compositional-checker')

compositional_candidate = J / 'compositional-accepted/candidate'
groups[compositional_candidate] = [p.stem for p in sorted(compositional_candidate.glob('*.lean'))]
assert len(groups[compositional_candidate]) == 39, 'Verified compositional cohort required'
folders.insert(1, compositional_candidate)

files = [J / 'compositional-accepted/cohort.json', Path(__file__), source, J / 'model/LEAN_PATH']
for home, stems in groups.items():
    for stem in stems:
        for ext in ['.lean', '.olean']:
            files.append(home / (stem + ext))
pins = {str(p): sha(p) for p in sorted(set(files))}
(B / 'inputs.json').write_text(json.dumps(pins, indent=2) + '\n')
(B / 'source.lean').write_bytes(source.read_bytes())
(B / 'helper.py').write_bytes(Path(__file__).read_bytes())
lp = ':'.join(map(str, folders))
(B / 'LEAN_PATH').write_text(lp + '\n')
cmd = ['/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean',
       '-DwarningAsError=true', '-R', str(D), '-o', str(artifact), str(source)]
start = time.monotonic()
with (B / 'compile.log').open('x') as f:
    p = subprocess.run(cmd, cwd=D, env={**os.environ, 'LEAN_PATH': lp}, stdout=f, stderr=subprocess.STDOUT)
unchanged = all(sha(Path(path)) == h for path, h in pins.items())
result = {'exit_code': p.returncode, 'seconds': time.monotonic() - start, 'command': cmd,
          'inputs_sha256': sha(B / 'inputs.json'), 'bound_inputs_unchanged': unchanged,
          'source_sha256': sha(source)}
if p.returncode == 0:
    result['artifact_sha256'] = sha(artifact)
(B / 'result.json').write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps(result), flush=True)
print((B / 'compile.log').read_text()[-18000:], flush=True)
sys.exit(0 if p.returncode == 0 and unchanged else 1)
