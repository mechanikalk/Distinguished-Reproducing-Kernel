# Inputs of the return structure and its coordinate action

The [two presentations](ReturnComplexObject.lean#L49) and [scale relation](ReturnComplexStep.lean#L53) are included below with the remaining definitions and their transitive dependencies. The [audit](complex-audit.json) also records every proof dependency.

## cs_object

`ReturnComplexObject` · definition

```lean
{X : Type} → (X → X → X → Prop) → (X → X → X → Prop) → Prop
fun {X} K U => Agree U K ∨ Agree U (cs_face_other K)
```

## ConstantRow

`NativeCodeKernel` · definition

```lean
{X : Type} → (X → X → X → Prop) → X → X → Prop
fun {X} K x z => ∀ (y : X), K x y z
```

## Thin

`NativeDirectionPanel` · definition

```lean
{X : Type} → (X → X → Prop) → Prop
fun {X} Q => ∀ {x y : X}, SameRow Q x y → ¬x ≠ y
```

## ProbeHit

`NativeGenerationProbesCore` · definition

```lean
{X : Type} → (X → X → Prop) → (X → X → Prop) → X → X → Prop
fun {X} Q D x y => ∃ t, D y t ∧ Q x t
```

## SameProbes

`NativeGenerationProbesCore` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → Prop
fun {X} Q x y u v => ∀ (D : X → X → Prop), Dilation Q D → (ProbeHit Q D x y ↔ ProbeHit Q D u v)
```

## IntrinsicSum

`NativeFrameTranslateProbe` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → Prop
fun {X} Q x y z => ∃ T, ProbeSum Q T ∧ T x y z
```

## KernelEdges

`NativeCodeKernel` · definition

```lean
{X : Type} → (X → X → X → Prop) → X → X → Prop
fun {X} K x y => ∃ z w, K x y z ∧ ConstantRow K z w
```

## Aligned

`NativePencilOrbitBase` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q x y => ∃ z, Radial Q x z ∧ SameRow Q z y
```

## Adjoint

`NativePolarTransportBase` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → Prop
fun {X} Q e f x z => Radial Q e z ∧ ∃ k, Grid Q e f e x k ∧ Same Q k z f
```

## Covers

`NativeStateSymmetryRelation` · definition

```lean
{X : Type} → (X → X → Prop) → Prop
fun {X} D => (∀ (x : X), ∃ y, D x y) ∧ ∀ (y : X), ∃ x, D x y
```

## DistinctAxis

`NativeStateSymmetryAcross` · definition

```lean
{X : Type} → (X → X → Prop) → X → Prop
fun {X} Q e => ∀ {x y : X}, Radial Q e x → SameRow Q y x → y = x
```

## FlipLabel

`NativeTriangleOpposite` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → Prop
fun {X} Q e a b => Origin Q a ∧ Origin Q b ∨ inverse Q e a b
```

## cs_add

`ReturnComplexBase` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → (X → Prop) × (X → Prop) → (X → Prop) × (X → Prop) → (X →
  Prop) × (X → Prop)
fun {X} Q e f α β => (mc_sum Q e f α.fst β.fst, mc_sum Q e f α.snd β.snd)
```

## cs_conj

`ReturnComplexBase` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → (X → Prop) × (X → Prop) → (X → Prop) × (X → Prop)
fun {X} Q e f o α => (α.fst, mc_neg Q e f o α.snd)
```

## cs_cube

`ReturnComplexStep` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → (X → Prop) × (X → Prop) → (X → Prop) × (X → Prop)
fun {X} Q e f o α => cs_mul Q e f o (cs_mul Q e f o α α) α
```

## cs_eq

`ReturnComplexBase` · definition

```lean
{X : Type} → (X → Prop) × (X → Prop) → (X → Prop) × (X → Prop) → Prop
fun {X} α β => sd_eq α.fst β.fst ∧ sd_eq α.snd β.snd
```

## cs_eval

`ReturnComplexEval` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → (X → Prop) × (X → Prop) → Prop
fun {X} Q e f i x α => ∃ a b, Cartesian Q e f i x a b ∧ sd_eq α.fst (mc_point Q e f a) ∧ sd_eq
  α.snd (mc_point Q e f b)
```

## cs_face_neg

`ReturnComplexFaceBase` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q y b => ∃ o, Origin Q o ∧ IntrinsicSum Q y b o
```

## cs_face_other

`ReturnComplexFaceBase` · definition

```lean
{X : Type} → (X → X → X → Prop) → X → X → X → Prop
fun {X} K x y z => ∃ o e, ConstantRow K o e ∧ cs_face_turn (Links K) e K x y z
```

## cs_face_turn

`ReturnComplexFaceBase` · definition

```lean
{X : Type} → (X → X → Prop) → X → (X → X → X → Prop) → X → X → X → Prop
fun {X} Q e K x y z => ∃ b, cs_face_neg Q y b ∧ ∃ a, K x b a ∧ FlipLabel Q e a z
```

## cs_face_valid

`ReturnComplexFaceSingle` · definition

```lean
{X : Type} → (X → X → X → Prop) → Prop
fun {X} K => pj_datum (Links K) ∧ ∃ e, DistinctAxis (Links K) e ∧ po_unit_row (Links K) e ∧ (Agree
  K (Dual (Links K) e true) ∨ Agree K (Dual (Links K) e false))
```

## cs_grid

`ReturnComplexGrid` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → (X → Prop) × (X → Prop) → (X → Prop) × (X → Prop) →
  Prop
fun {X} Q e f i x α β => ∃ a b, Grid Q e f a b x ∧ cs_eval Q e f i a α ∧ cs_eval Q e f i b β
```

## cs_inside

`ReturnComplexPlane` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → (X → Prop) → Prop
fun {X} Q e f U => ∃ t, lub_upper Q e f U t ∧ NormLess Q e t e
```

## cs_length

`ReturnComplexPlane` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → (X → Prop) × (X → Prop) → (X → Prop) × (X → Prop) → X →
  Prop
fun {X} Q e f o α β => mc_sum Q e f (cs_norm Q e f o α) (cs_norm Q e f o β)
```

## cs_mul

`ReturnComplexBase` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → (X → Prop) × (X → Prop) → (X → Prop) × (X → Prop) → (X →
  Prop) × (X → Prop)
fun {X} Q e f o α β => (mc_sum Q e f (sd_mul Q e f o α.fst β.fst) (mc_neg Q e f o (sd_mul Q e f o
  α.snd β.snd)), mc_sum Q e f (sd_mul Q e f o α.fst β.snd) (sd_mul Q e f o α.snd β.fst))
```

## cs_neg

`ReturnComplexBase` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → (X → Prop) × (X → Prop) → (X → Prop) × (X → Prop)
fun {X} Q e f o α => (mc_neg Q e f o α.fst, mc_neg Q e f o α.snd)
```

## cs_norm

`ReturnComplexBase` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → (X → Prop) × (X → Prop) → X → Prop
fun {X} Q e f o α => mc_sum Q e f (sd_mul Q e f o α.fst α.fst) (sd_mul Q e f o α.snd α.snd)
```

## cs_one

`ReturnComplexBase` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → (X → Prop) × (X → Prop)
fun {X} Q e f o => cs_real Q e f o (mc_point Q e f e)
```

## cs_pair

`ReturnComplexPlane` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → (X → Prop) × (X → Prop) → (X → Prop) × (X → Prop) → (X →
  Prop) × (X → Prop) → (X → Prop) × (X → Prop) → (X → Prop) × (X → Prop)
fun {X} Q e f o α β γ δ => cs_add Q e f (cs_mul Q e f o α (cs_conj Q e f o γ)) (cs_mul Q e f o β
  (cs_conj Q e f o δ))
```

## cs_real

`ReturnComplexBase` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → (X → Prop) → (X → Prop) × (X → Prop)
fun {X} Q e f o U => (U, mc_point Q e f o)
```

## cs_state

`ReturnComplexBase` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → (X → Prop) × (X → Prop) → Prop
fun {X} Q e f α => mc_state Q e f α.fst ∧ mc_state Q e f α.snd
```

## cs_step

`ReturnComplexStep` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → (X → Prop) × (X → Prop) → (X → Prop) × (X → Prop) → (X →
  Prop) × (X → Prop) → Prop
fun {X} Q e f o α β γ => cs_eq (cs_mul Q e f o (cs_weight Q e f o α) β) γ
```

## cs_weight

`ReturnComplexStep` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → (X → Prop) × (X → Prop) → (X → Prop) × (X → Prop)
fun {X} Q e f o α => cs_cube Q e f o (cs_add Q e f (cs_one Q e f o) α)
```

## cs_zero

`ReturnComplexBase` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → (X → Prop) × (X → Prop)
fun {X} Q e f o => cs_real Q e f o (mc_point Q e f o)
```

## dr_invariant

`ReturnDirectionEigen` · definition

```lean
{X : Type} → (X → X → Prop) → (X → X → Prop) → Prop
fun {X} Q M => ∃ x y, ¬Origin Q x ∧ M x y ∧ Aligned Q x y
```

## lub_upper

`ReturnCompletionBase` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → (X → Prop) → X → Prop
fun {X} Q e f U b => Adjoint Q e f b b ∧ ∀ (x : X), U x → NormBelow Q e f x b
```

## mc_hull

`ReturnMacBase` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → (X → Prop) → X → Prop
fun {X} Q e f U x => Adjoint Q e f x x ∧ ∀ (b : X), lub_upper Q e f U b → NormBelow Q e f x b
```

## mc_neg

`ReturnMacNeg` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → (X → Prop) → X → Prop
fun {X} Q e f o U x => ∃ b, lub_upper Q e f U b ∧ Plus Q e f x b o
```

## mc_point

`ReturnMacBase` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → Prop
fun {X} Q e f x z => NormBelow Q e f z x
```

## mc_pos

`ReturnMacBase` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → (X → Prop) → Prop
fun {X} Q e f o U => mc_state Q e f U ∧ U o
```

## mc_state

`ReturnMacBase` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → (X → Prop) → Prop
fun {X} Q e f U => (∃ x, U x) ∧ (∃ b, lub_upper Q e f U b) ∧ ∀ (x : X), U x ↔ mc_hull Q e f U x
```

## mc_sum

`ReturnMacBase` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → (X → Prop) → (X → Prop) → X → Prop
fun {X} Q e f U V => mc_hull Q e f fun z => ∃ x y, U x ∧ V y ∧ Plus Q e f x y z
```

## pj_axis

`ReturnProjectivityFrame` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q e o => ∀ (a : X), Radial Q e a → a = o ∨ (∃ M N, sc_pair Q M N ∧ M e a) ∧ ∀ (b : X),
  SameRow Q a b → b = a
```

## pj_base

`ReturnProjectivityReconstruct` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q e o => sc_base Q e o ∧ pj_axis Q e o ∧ pj_support Q e
```

## pj_bound

`ReturnProjectivityBound` · definition

```lean
{X : Type} → (X → X → Prop) → Prop
fun {X} Q => ∀ (M N : X → X → Prop), pj_pair Q M N → ∀ (x y : X), ¬Origin Q x → ¬Origin Q y →
  ¬Aligned Q x y → pj_fixes Q M x → pj_fixes Q M y → ∀ (z : X), pj_fixes Q M z → Aligned Q x z ∨
  Aligned Q y z ∨ ∀ (w : X), pj_fixes Q M w
```

## pj_datum

`ReturnProjectivityFixed` · definition

```lean
{X : Type} → (X → X → Prop) → Prop
fun {X} Q => ∃ e, DistinctAxis Q e ∧ ∃ Y R G E O, (Bridge Q R G ∨ Bridge Q (po_other R) G) ∧ G e E
  ∧ pj_law R E O
```

## pj_fixes

`ReturnProjectivityBase` · definition

```lean
{X : Type} → (X → X → Prop) → (X → X → Prop) → X → Prop
fun {X} Q M x => ∃ u, M x u ∧ Aligned Q x u
```

## pj_law

`ReturnProjectivityLaw` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q e o => pj_base Q e o ∧ pj_bound Q ∧ pj_one Q
```

## pj_one

`ReturnProjectivityBase` · definition

```lean
{X : Type} → (X → X → Prop) → Prop
fun {X} Q => ∀ (M N : X → X → Prop), pj_pair Q M N → dr_invariant Q M
```

## pj_pair

`ReturnProjectivityBase` · definition

```lean
{X : Type} → (X → X → Prop) → (X → X → Prop) → (X → X → Prop) → Prop
fun {X} Q M N => Covers M ∧ Covers N ∧ ∀ {x y u v : X}, M x u → N y v → SameProbes Q x y u v
```

## pj_support

`ReturnProjectivityFrame` · definition

```lean
{X : Type} → (X → X → Prop) → X → Prop
fun {X} Q e => ∃ M N, pj_pair Q M N ∧ pj_fixes Q M e ∧ (∀ (x : X), sx_quiet Q e x → pj_fixes Q M
  x) ∧ ∃ b u, Q b e ∧ Q u e ∧ M b u ∧ ¬Aligned Q b u
```

## pm_mul

`ReturnProdBase` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → (X → Prop) → (X → Prop) → X → Prop
fun {X} Q e f o U V => mc_hull Q e f (pm_raw Q e f o U V)
```

## pm_raw

`ReturnProdBase` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → (X → Prop) → (X → Prop) → X → Prop
fun {X} Q e f o U V z => ∃ x y, U x ∧ NormBelow Q e f o x ∧ V y ∧ NormBelow Q e f o y ∧ Times Q e
  f x y z
```

## po_flip

`ReturnPolarityBase` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → Prop
fun {X} Q o x y => ∃ z, po_neg Q o y z ∧ Q x z
```

## po_neg

`ReturnPolarityBase` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → Prop
fun {X} Q o x y => IntrinsicSum Q x y o
```

## po_other

`ReturnPolarityCore` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q x y => ∃ o, Origin Q o ∧ po_flip Q o x y
```

## po_unit_row

`ReturnPolarityUnit` · definition

```lean
{X : Type} → (X → X → Prop) → X → Prop
fun {X} Q x => Q x x ∨ po_other Q x x
```

## sc_base

`SymmetryCoreBase` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q e o => (∀ (x y : X), Q x y → Q y x) ∧ Thin Q ∧ Origin Q o ∧ sc_shift Q e o ∧ (∀ (x : X),
  ∃ y D, sc_turn Q D ∧ D x y ∧ Aligned Q e y) ∧ ∀ (x : X), (∃ t, Radial Q e t ∧ Q x t) ∨ sx_quiet
  Q e x
```

## sc_pair

`SymmetryCorePair` · definition

```lean
{X : Type} → (X → X → Prop) → (X → X → Prop) → (X → X → Prop) → Prop
fun {X} Q M N => LineMotion Q M ∧ LineMotion Q N ∧ ∀ {x y u v : X}, M x u → N y v → (Q x y ↔ Q u
  v)
```

## sc_shift

`SymmetryCoreShift` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q e o => ∃ M a, Parallel Q M ∧ M a o ∧ Q a e ∧ M o e ∧ ∀ (x : X), ∃ T y, Parallel Q T ∧ T
  o x ∧ T e y ∧ M x y
```

## sc_turn

`SymmetryCorePair` · definition

```lean
{X : Type} → (X → X → Prop) → (X → X → Prop) → Prop
fun {X} Q D => (∀ (x : X), ∃ y, D x y) ∧ (∀ (y : X), ∃ x, D x y) ∧ ∀ {x y u v : X}, D x u → D y v
  → ∀ (M N : X → X → Prop), sc_pair Q M N → (ProbeHit Q M x y ↔ ProbeHit Q M u v)
```

## sd_eq

`ReturnSignedBase` · definition

```lean
{X : Type} → (X → Prop) → (X → Prop) → Prop
fun {X} U V => ∀ (x : X), U x ↔ V x
```

## sd_extend

`ReturnSignedLift` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → ((X → Prop) → X → Prop) → (X → Prop) → X → Prop
fun {X} Q e f o G U x => ∃ A B, sd_rep Q e f o U A B ∧ mc_sum Q e f (G A) (mc_neg Q e f o (G B)) x
```

## sd_mul

`ReturnSignedMaps` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → (X → Prop) → (X → Prop) → X → Prop
fun {X} Q e f o U V => sd_extend Q e f o (fun A => sd_extend Q e f o (pm_mul Q e f o A) V) U
```

## sd_rep

`ReturnSignedSplit` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → (X → Prop) → (X → Prop) → (X → Prop) → Prop
fun {X} Q e f o U A B => mc_pos Q e f o A ∧ mc_pos Q e f o B ∧ sd_eq (mc_sum Q e f U B) A
```

## sx_quiet

`SymmetryTrackHidden` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q e x => ∀ (t : X), Radial Q e t → ¬Q x t
```

## LineMotion

`NativeTotalPairs` · definition

```lean
{X : Type} → (X → X → Prop) → (X → X → Prop) → Prop
fun {X} Q T => (∀ (x : X), ∃ y, T x y) ∧ (∀ (y : X), ∃ x, T x y) ∧ ∀ {x y : X}, T x y → ∀ (k : X),
  Aligned Q k x ↔ Aligned Q k y
```

## Links

`NativeSightResponse` · definition

```lean
{X : Type} → (X → X → X → Prop) → X → X → Prop
fun {X} K x y => KernelEdges K x y ∨ KernelEdges K y x
```

## NormBelow

`NativeUnitOrder` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → Prop
fun {X} Q e f x y => ∃ r, SquareValue Q e f r ∧ Plus Q e f x r y
```

## NormLess

`NativeNormLocate` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → Prop
fun {X} Q e x y => NormTest Q e x y ∧ x ≠ y
```

## NormTest

`NativeUnitCompare` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → Prop
fun {X} Q e x y => ∃ z r, pairing Q e z z r ∧ plus Q e x r y
```

## SquareValue

`NativeAntipodeRepresent` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → Prop
fun {X} Q e f a => ∃ x u, Adjoint Q e f x u ∧ Times Q e f x u a
```

## form

`NativeFrameCalculus` · definition

```lean
{X : Type} → (X → X → Prop) → X → Bool → X → X → X → Prop
fun {X} Q e s x y z => ∃ a, pairing Q e x y a ∧ if s = true then plus Q e e a z else minus Q e e a
  z
```

## inverse

`NativeFrameCalculus` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → Prop
fun {X} Q e x y => times Q e x y e
```

## minus

`NativeFrameCalculus` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → Prop
fun {X} Q e x y z => plus Q e y z x
```

## pairing

`NativeFrameCalculus` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → Prop
fun {X} => ProjectivePairing
```

## plus

`NativeFrameCalculus` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → Prop
fun {X} => ProjectivePlus
```

## times

`NativeFrameCalculus` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → Prop
fun {X} => ProjectiveTimes
```

## ProjectivePairing

`NativeFrameProjectivePair` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → Prop
fun {X} Q e x y z => Radial Q e z ∧ ∀ (s v : X), ProjectiveScale Q e s y v → (Q z s ↔ Q x v)
```

## ProjectivePlus

`NativeFrameProjective` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → Prop
fun {X} Q e x y z => Radial Q e x ∧ Radial Q e y ∧ Radial Q e z ∧ IntrinsicSum Q x y z
```

## ProjectiveScale

`NativeFrameProjectivePair` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → Prop
fun {X} Q e x y z => Radial Q e x ∧ ∃ T w, Dilation Q T ∧ T e x ∧ T y w ∧ SameRow Q w z
```

## ProjectiveTimes

`NativeFrameDilation` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → Prop
fun {X} Q e x y z => Radial Q e x ∧ Radial Q e y ∧ Radial Q e z ∧ ∃ T, Dilation Q T ∧ T e x ∧ T y
  z
```

## Agree

`NativeSeedReturn` · definition

```lean
{X : Type} → (X → X → X → Prop) → (X → X → X → Prop) → Prop
fun {X} K L => ∀ (x y z : X), K x y z ↔ L x y z
```

## Cube

`NativeSeedCube` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → Prop
fun {X} Q e a z => ∃ b, times Q e a a b ∧ times Q e b a z
```

## Dual

`NativeSeedCube` · definition

```lean
{X : Type} → (X → X → Prop) → X → Bool → X → X → X → Prop
fun {X} Q e s x y z => ∃ a, form Q e s x y a ∧ if s = true then Cube Q e a z else ∃ d, Cube Q e a
  d ∧ (Origin Q d ∧ Origin Q z ∨ inverse Q e d z)
```

## SameRow

`NativePolarNames` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q x y => ∀ (z : X), Q x z ↔ Q y z
```

## Corner

`NativeIncidenceGrid` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → Prop
fun {X} P e f d => Same P e e d ∧ Same P f f d
```

## Grid

`NativeIncidenceGrid` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → X → Prop
fun {X} P e f a b z => Radial P e a ∧ Radial P e b ∧ Same P e a z ∧ ∃ d w, Corner P e f d ∧ Radial
  P d w ∧ Same P e b w ∧ Same P f z w
```

## Origin

`NativeRadial` · definition

```lean
{X : Type} → (X → X → Prop) → X → Prop
fun {X} P x => ∀ (y : X), ¬P x y
```

## Plus

`NativePlaneArithmetic` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → X → Prop
fun {X} P e f a b c => Radial P e c ∧ ∃ z d, Grid P e f a b z ∧ Corner P e f d ∧ Same P d z c
```

## Radial

`NativeRadial` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} P x y => x = y ∨ ¬∃ z, P x z ∧ P y z
```

## Same

`NativeIncidenceGrid` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → Prop
fun {X} P e x y => ∀ (w : X), Radial P e w → (P x w ↔ P y w)
```

## Times

`NativePlaneArithmetic` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → X → Prop
fun {X} P e f a b c => ∃ z w, Grid P e f a c z ∧ Grid P e f e b w ∧ Radial P w z
```

## Other declarations

* `And` · inductive in `Init.Prelude`
* `And.intro` · constructor in `Init.Prelude`
* `Bool` · inductive in `Init.Prelude`
* `Bool.casesOn` · definition in `Init.Prelude`
* `Bool.decEq` · definition in `Init.Prelude`
* `Bool.decEq.match_1` · definition in `Init.Prelude`
* `Bool.false` · constructor in `Init.Prelude`
* `Bool.noConfusion` · definition in `Init.Prelude`
* `Bool.noConfusionType` · definition in `Init.Prelude`
* `Bool.rec` · recursor in `Init.Prelude`
* `Bool.true` · constructor in `Init.Prelude`
* `Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge` · inductive in `NativeProfileBridge`
* `Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge.mk` · constructor in `NativeProfileBridge`

```lean
∀ {X Y : Type} {Q : X → X → Prop} {R : Y → Y → Prop} {G : X → Y → Prop}, (∀ (x : X), ∃ y, G x y) →
  (∀ (y : Y), ∃ x, G x y) → (∀ {x y : X} {p q : Y}, G x p → G y q → (Q x y ↔ R p q)) → Bridge Q R
  G
```

* `Concise.NativeIncidenceDiagram.LocalBook.Profile.Dilation` · inductive in `NativeFrameDilation`
* `Concise.NativeIncidenceDiagram.LocalBook.Profile.Dilation.mk` · constructor in `NativeFrameDilation`

```lean
∀ {X : Type} {Q T : X → X → Prop}, (∀ (x : X), ∃ y, T x y) → (∀ {x y : X}, T x y → Radial Q x y) →
  (∀ {k x y u v : X}, ¬Origin Q k → Same Q k x y → T x u → T y v → Same Q k u v) → Dilation Q T
```

* `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel` · inductive in `NativeGenerationShiftCore`
* `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel.mk` · constructor in `NativeGenerationShiftCore`

```lean
∀ {X : Type} {Q M : X → X → Prop}, (∀ (x : X), ∃ y, M x y) → (∀ (y : X), ∃ x, M x y) → (∀ {k x y u
  v : X}, ¬Origin Q k → M x u → M y v → (Same Q k x y ↔ Same Q k u v)) → Parallel Q M
```

* `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cartesian` · inductive in `NativeTriangleBase`
* `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cartesian.mk` · constructor in `NativeTriangleBase`

```lean
∀ {X : Type} {Q : X → X → Prop} {e f i x a b : X}, Adjoint Q e f a a → Adjoint Q e f b b → (∃ u,
  Times Q e f i b u ∧ Plus Q e f a u x) → Cartesian Q e f i x a b
```

* `Concise.NativeIncidenceDiagram.LocalBook.Profile.ProbeSum` · inductive in `NativeFrameTranslateProbe`
* `Concise.NativeIncidenceDiagram.LocalBook.Profile.ProbeSum.mk` · constructor in `NativeFrameTranslateProbe`

```lean
∀ {X : Type} {Q : X → X → Prop} {T : X → X → X → Prop}, (∀ (x y : X), ∃ z, T x y z) → (∀ {o : X},
  Origin Q o → ∀ (x : X), T o x x ∧ T x o x) → (∀ {k x u y v z w : X}, ¬Origin Q k → Same Q k x u
  → Same Q k y v → T x y z → T u v w → Same Q k z w) → ProbeSum Q T
```

* `Decidable` · inductive in `Init.Prelude`
* `Decidable.casesOn` · definition in `Init.Prelude`
* `Decidable.isFalse` · constructor in `Init.Prelude`
* `Decidable.isTrue` · constructor in `Init.Prelude`
* `Decidable.rec` · recursor in `Init.Prelude`
* `DecidableEq` · definition in `Init.Prelude`
* `Eq` · inductive in `Init.Prelude`
* `Eq.ndrec` · definition in `Init.Prelude`
* `Eq.rec` · recursor in `Init.Prelude`
* `Eq.refl` · constructor in `Init.Prelude`
* `Exists` · inductive in `Init.Core`
* `Exists.intro` · constructor in `Init.Core`
* `False` · inductive in `Init.Prelude`
* `Iff` · inductive in `Init.Core`
* `Iff.intro` · constructor in `Init.Core`
* `Ne` · definition in `Init.Core`
* `Not` · definition in `Init.Prelude`
* `Or` · inductive in `Init.Prelude`
* `Or.inl` · constructor in `Init.Prelude`
* `Or.inr` · constructor in `Init.Prelude`
* `PUnit` · inductive in `Init.Prelude`
* `PUnit.unit` · constructor in `Init.Prelude`
* `Prod` · inductive in `Init.Prelude`
* `Prod.fst` · definition in `Init.Prelude`
* `Prod.mk` · constructor in `Init.Prelude`

```lean
{α : Type u} → {β : Type v} → α → β → α × β
```

* `Prod.snd` · definition in `Init.Prelude`
* `Unit` · definition in `Init.Prelude`
* `Unit.unit` · definition in `Init.Prelude`
* `instDecidableEqBool` · definition in `Init.Prelude`
* `ite` · definition in `Init.Prelude`
* `rfl` · definition in `Init.Prelude`
