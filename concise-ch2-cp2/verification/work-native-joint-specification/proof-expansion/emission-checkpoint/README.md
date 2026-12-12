This experiment expands the existing full joint raw certificate into literal constructor data so that a separate Lean kernel check can avoid reducing the certificate-building functions.

The original runtime probe has 569 logical proof nodes, depth 77, and 74 rule leaves. Its expanded literal occupies 3,503,413 bytes, including 533,669 rendered payload nodes. The latter counts one node for each constructor/application, list container, numeral, and Boolean; it is not a Lean expression-size count.

`NativeJointSpecificationLiteral.lean` contains only raw data and imports the two generic rule-code modules. It does not assert acceptance. Any mathematical result must come from a separate kernel-checked acceptance theorem for the unchanged `Concise.NativeJointSentence.sentence`, followed by the existing generic checker soundness and source interpretation. Equality with the original builder is not needed for that entailment and is not asserted here.

`Emit.lean` is an untrusted exhaustive serializer of the raw syntax and every proof/rule constructor. `emit-1` binds its source, the exact probe source and compiled artifact, and the probe's proof inputs, then verifies those inputs after emission. A historical Python build wrapper changed after the probe; that discrepancy is recorded explicitly and is not classified as proof-source drift.

The original generator-based full kernel run was terminated with exit -9 and no Lean diagnostic. This package makes no claim about that termination's cause. The failed initial size measurement is also preserved: code generation could not resolve the generated `Sum._sizeOf_inst`; the successful second measurement counts only the logical proof constructors directly.

The emitted data module subsequently passed a separate strict Lean compilation in 25.98 seconds (`literal-data-build-1`). That checks its type as raw proof data; it does not establish checker acceptance. Its compiled artifact is included for the separate acceptance step.
