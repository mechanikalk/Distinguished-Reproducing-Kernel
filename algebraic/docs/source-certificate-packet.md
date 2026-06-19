# Source Certificate Packet

This note records the paper-facing endpoint added in Stage 6:

```text
formalization/Stage6SourceCertificatePacket.lean
```

The goal is practical: a downstream DRK/FPL source paper should be able to
fill one packet instead of reverse-engineering the nested Stage 5 source
theorem wrappers.

For exact theorem signatures to fill these packets, see:

```text
docs/source-packet-implementation-checklist.md
```

## Checked Packet Names

Fixed selected FPL provenance:

```text
SelectedCH2SourceCertificatePacketAt
```

Concrete selected FPL ladder output:

```text
SelectedCH2SourceCertificatePacketForSelection
```

The selected-ladder packet has exactly three fields:

```text
boundary : SelectedCH2BoundaryFieldObligationsForSelection selection
kernel   : SelectedCH2KernelFieldObligationsForSelection selection
forces   : SelectedCH2ForcesFieldObligations
```

Stage 6 also names the three independently reviewable subpackets:

```text
SelectedCH2BoundarySourcePacketForSelection
SelectedCH2KernelSourcePacketForSelection
SelectedCH2ForcesSourcePacket
```

and assembles them by:

```text
SelectedCH2SourceCertificatePacketForSelection.ofSubpackets
```

Stage 6 now also names the review-facing triple of those three source-paper
outputs:

```text
SelectedCH2SourceSubpacketTripleForSelection
```

Lean checks both the subpacket existence normal form and the direct raw-source
normal form:

```text
selectedCH2SourceCertificatePacketForSelection_iff_exists_subpackets
selectedCH2SourceSubpacketTripleForSelection_iff_sourceCertificatePacket
selectedCH2RawSourceTheoremForSelection_iff_sourceSubpacketTriple
```

These are the same three source-paper blocks exposed by Stage 5:

1. selected Heisenberg/contact chart, carrier equivalence, infinity-density
   convention, and compactified contact-density identity;
2. selected global Bergman power-law model kernel equals the pulled-back
   two-dimensional Euclidean-ball power-law kernel in the selected normalized
   ball chart;
3. generalized-forces intake, response availability, no-fluid-regularity scope
   gate, and sector pull-through proofs.

## Checked Conversions

The packet can be filled from the three available source-paper routes:

```text
SelectedCH2SourceCertificatePacketForSelection.ofPartObligations
SelectedCH2SourceCertificatePacketForSelection.ofSourceTheorems
SelectedCH2SourceCertificatePacketForSelection.ofRawSourceComponents
SelectedCH2SourceCertificatePacketForSelection.ofSubpackets
```

The subpackets have matching constructors from field obligations, named source
theorems, and raw data:

```text
SelectedCH2BoundarySourcePacketForSelection.ofFieldObligations
SelectedCH2BoundarySourcePacketForSelection.ofSourceTheorem
SelectedCH2BoundarySourcePacketForSelection.ofRawBoundarySourceData
SelectedCH2KernelSourcePacketForSelection.ofFieldObligations
SelectedCH2KernelSourcePacketForSelection.ofSourceTheorem
SelectedCH2KernelSourcePacketForSelection.ofRawKernelSourceData
SelectedCH2ForcesSourcePacket.ofFieldObligations
SelectedCH2ForcesSourcePacket.ofSourceTheorem
SelectedCH2ForcesSourcePacket.ofRawForcesSourceData
```

They also expose readouts for the actual supplied data:

```text
SelectedCH2BoundarySourcePacketForSelection.chart
SelectedCH2BoundarySourcePacketForSelection.contactCarrierEquiv
SelectedCH2BoundarySourcePacketForSelection.infinityDensity
SelectedCH2BoundarySourcePacketForSelection.chart_contactVolumeDensity_eq
SelectedCH2KernelSourcePacketForSelection.globalPowerLaw_modelKernel_eq_selectedBallFormula
SelectedCH2ForcesSourcePacket.intake
SelectedCH2ForcesSourcePacket.sectorPullThrough
SelectedCH2ForcesSourcePacket.sectorVocabularyAvailable
SelectedCH2ForcesSourcePacket.responseCalculusAvailable
SelectedCH2ForcesSourcePacket.noFluidRegularityTheoremClaimed
SelectedCH2ForcesSourcePacket.hAThetaAvailable
SelectedCH2ForcesSourcePacket.tUAThetaAvailable
SelectedCH2ForcesSourcePacket.connectionDirectionSplits
SelectedCH2ForcesSourcePacket.firstResponsePullsThrough
SelectedCH2ForcesSourcePacket.hAThetaPullsThrough
SelectedCH2ForcesSourcePacket.tUAThetaPullsThrough
```

The packet converts to the raw theorem:

```text
selectedCH2RawSourceTheoremForSelection_of_sourceCertificatePacket
selectedCH2RawSourceTheoremForSelection_iff_sourceCertificatePacket
```

It converts to the selected-ladder modular capstone:

```text
sourceTheoremForSelection_of_sourceCertificatePacket
sourceTheoremForSelection_of_sourceSubpackets
```

It produces theorem-facing closure-calculus data:

```text
selectedCH2ClosureCalculusTheoremData_nonempty_of_sourceCertificatePacket
selectedCH2ClosureCalculusTheoremData_nonempty_of_sourceSubpackets
SelectedCH2SourceCertificatePacketForSelection.theoremData_exists_with_rawSourceForSelection
```

The fixed-provenance packet has matching readouts:

```text
SelectedCH2SourceCertificatePacketAt.toRawSourceFieldObligationsAt
SelectedCH2SourceCertificatePacketAt.toRawSourceFieldObligations
SelectedCH2SourceCertificatePacketAt.rawSourceTheorem
SelectedCH2SourceCertificatePacketAt.sourceTheorem
SelectedCH2SourceCertificatePacketAt.theoremData_nonempty
SelectedCH2SourceCertificatePacketAt.theoremData_exists_with_rawSource
selectedCH2SourceCertificatePacketAt_iff_fieldObligationsAt
```

## Recommended Source-Paper Shape

For a concrete selected ladder output, a source paper should prove a theorem of
this shape:

```lean
theorem selectedCH2_sourceCertificatePacket
    {P : ReproductionProblem}
    (selection : NoFreeParameters.SelectionFromLadderData P) :
    SelectedCH2SourceCertificatePacketForSelection selection := by
  -- boundary := selected chart/carrier/density theorem
  -- kernel   := selected normalized-ball kernel formula theorem
  -- forces   := generalized-forces gate theorem
```

Then the final selected-ladder source theorem is immediate:

```lean
exact sourceTheoremForSelection_of_sourceCertificatePacket
  (selectedCH2_sourceCertificatePacket selection)
```

This packet is not a weaker substitute for the raw source theorem.  Lean checks
that it is equivalent to the selected-ladder raw source theorem:

```text
SelectedCH2RawSourceTheoremForSelection selection
```

and therefore remains the preferred audit target for completion.

## Verification

Use the FPL Lake environment with the local algebraic modules on the Lean path:

```sh
cd /Users/socrates/projects/physics/fpl
LEAN_PATH=/Users/socrates/projects/physics/algebraic/formalization:/private/tmp/algebraic-olean \
  /Users/socrates/.elan/bin/lake env lean \
  /Users/socrates/projects/physics/algebraic/formalization/Stage6SourceCertificatePacket.lean
```

Current result: succeeds.
