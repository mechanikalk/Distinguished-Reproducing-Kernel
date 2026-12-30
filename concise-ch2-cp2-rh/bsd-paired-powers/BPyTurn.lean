import BPyColumn
import BPyGain
import BPyBalance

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
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- A two-place advance at the same depth. The retained column
    dominates the masked column again, with the opposite sign. -/
theorem bpy_turn (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (blank : BUCoeff Q e o A B h p o) (hr : CountPrime Q e o r) (cut : CountDvd Q e o r h)
    (pp : am_mul Q e o p p d) (rr : am_mul Q e o r r l)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hJ : rc_count Q e o J) (nJ : ¬ SameRow Q J o) (ij : Within Q e o i J)
    (ii : am_mul Q e o J J q)
    (gap : ∃ t, rc_count Q e o t ∧ IntrinsicSum Q q q t ∧ Within Q e o t p)
    (pa : rpow_at Q e o p k a) (rb : rpow_at Q e o r k b)
    (da : am_mul Q e o d a c) (lb : am_mul Q e o l b t)
    (ax : G a x) (bz : G b z) (cy : G c y) (ts : G t s)
    (prev : (rc_count Q e o x ∧ Within Q e o z x) ∨
      (∃ u, rc_count Q e o u ∧ IntrinsicSum Q x u o ∧ Within Q e o z u)) :
    ((rc_count Q e o y ∧ Within Q e o s y) ∨
      (∃ u, rc_count Q e o u ∧ IntrinsicSum Q y u o ∧ Within Q e o s u)) ∧
    ((∃ u, rc_count Q e o u ∧ IntrinsicSum Q x u o ∧ rc_count Q e o y ∧ Within Q e o u y) ∨
      (∃ u, rc_count Q e o u ∧ IntrinsicSum Q y u o ∧ rc_count Q e o x ∧ Within Q e o x u)) ∧
    ∀ i j k, (rc_count Q e o i ∧ (SameRow Q x i ∨ IntrinsicSum Q i x o)) →
      (rc_count Q e o j ∧ (SameRow Q y j ∨ IntrinsicSum Q j y o)) → am_mul Q e o q i k →
        Within Q e o k j := by
  obtain ⟨hi,data⟩ := bo_layer w (bu_reading w hA hB mask).1 path
  obtain ⟨hb,nb⟩ := tally_input w ((multiplicity_power w hr rb r).1 am_refl)
  obtain ⟨m,hm,rm⟩ := cd_mul w hr.1 hb
  obtain ⟨v,mv⟩ := data.1 m hm (aq_live w rm hr.2.1 nb)
  obtain ⟨j,kj⟩ := (an_group w).reversible.toProbeSum.total k e
  obtain ⟨hz,_,_,u,iz,vu⟩ := bpy_column w hA hB mask hr cut path rb rm bz mv
  obtain ⟨_,hs,_,g,iv,sg⟩ := bpy_column w hA hB mask hr cut path
    (rpow_succ rb kj rm) (bhc_assoc w rr rm lb) mv ts
  obtain ⟨f',_,iu⟩ := cd_mul w hi (count_mul w hi hz iz)
  have sf := within_trans w sg (be_mono w hi vu iv iu)
  obtain ⟨t',px,step⟩ := bpy_balance w hA hB mask hp keep blank hr cut pp rr path
    pa rb da lb ax cy ts
  obtain ⟨j',hj',iz'⟩ := cd_mul w hJ hz
  obtain ⟨m',_,iu'⟩ := cd_mul w hJ hj'
  obtain ⟨a₁,_,au⟩ := cd_mul w hi hj'
  have uj := be_mono w hz ij (aq_comm w iz (cd_axis w hz)) (aq_comm w iz' (cd_axis w hz))
  have sg' := within_trans w sf (within_trans w (be_mono w hi uj iu au)
    (be_mono w hj' ij (aq_comm w au (cd_axis w hj')) (aq_comm w iu' (cd_axis w hj'))))
  have hq := count_mul w hJ hJ ii
  obtain ⟨raised,swapped⟩ := bpy_signs w hp.1 hq hz hs (be_pos w hq (aq_live w ii nJ nJ))
    gap (am_compose w ii iz' iu') sg' px step prev
  exact ⟨raised,swapped,fun _ _ _ => bpy_gain w hp.1 hq hz hs (be_pos w hq (aq_live w ii nJ nJ))
    gap (am_compose w ii iz' iu') sg' px step prev⟩

#print axioms bpy_turn
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
