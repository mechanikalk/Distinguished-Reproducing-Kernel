import BDRoots

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}


variable {α : Type} {I : α → Prop} {F : (α → X → Prop) → X → Prop}
variable {ι : α} {A : X → X → (α → X) → (α → X) → Prop}
variable {C : X → X → X → X → X → X → X → X → X → X → Prop}
variable {H : (((X → X → X) × α × α) → X → Prop) → X → Prop}
variable {N : (X × (((X → X → X) × α × α) → X)) × (X × (((X → X → X) × α × α) → X))}

variable {g h Y : X}

/-- A proposed expansion without a constant term must vanish
    at the original sample. No alignment of the proposed coefficients
    or independent derivative is required. -/
theorem bd_start (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (seq : HVSequence Q e o i p C) (en : IntrinsicSum Q e n q)
    (read : BDRead Q e o x y u z) (exp : BDExpansion Q e o C x m j) :
    BSDOrderOne Q o C z := by
  have grp := an_group w
  have rz := (bd_axis w read).2.2.2
  obtain ⟨T,qz⟩ := grp.reversible.toProbeSum.total q z
  have val := bsd_prime_trial w hi hp pn en rz qz seq
  obtain ⟨_,_,_,_,prod⟩ := (exp x y u z o read
    ((grp.reversible.toProbeSum.zero (ra_origin w) x).2) T).mp val
  exact (bm_zero w hi hp pn seq en rz).mpr ((ag_rows w am_refl am_refl
    ((am_zero w prod).mpr (.inl am_refl))).mp qz)

/-- The difference selects the sign. For arbitrary proposed
    coefficients the exact expansion is equivalent to the signed
    rank test and the two coefficient identifications. -/
theorem bd_signed (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (seq : HVSequence Q e o i p C) (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j)
    (balance : BSDBalance Q e o i p C I F ι A H N)
    (read : BDRead Q e o x y u z)
    (ya : IntrinsicSum Q y a x) (aa : am_mul Q e o a a z)
    (rh : Aligned Q e h) (ih : am_mul Q e o i h a) :
    BDExpansion Q e o C x m Y ↔
      BSDRankOne Q e o H (HKJoin ι ι A A o o) N h ∧ am_mul Q e o j a m ∧ SameRow Q Y j := by
  have rank := (balance h a z rh ih aa).1
  have pair := (bd_order w hi hp pn seq two en nn read).trans (bd_six w read)
  constructor
  · intro exp
    have order := bd_start w hi hp pn seq en read exp
    obtain ⟨_,ja,_⟩ := am_total w (am_closed w nn (ad_axis w nn)) a
    have known := bd_expand w hi hp pn seq two en nn (pair.mp order) ya ja
    have eq := bd_unique w hi hp pn seq two en (bd_axis w read).1 known exp
    exact ⟨rank.mp order,am_move w ja am_refl am_refl (am_rev eq.1),eq.2⟩
  rintro ⟨one,ja,same⟩
  exact bd_expand w hi hp pn seq two en (am_move w nn am_refl am_refl (am_rev same))
    (pair.mp (rank.mpr one)) ya (am_move w ja (am_rev same) am_refl am_refl)

#print axioms bd_start
#print axioms bd_signed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
