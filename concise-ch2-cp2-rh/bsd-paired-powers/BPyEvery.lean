import BPyLift
import BPyLoss
import BPyFlip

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

/-- A scale at least two yields at least k after k iterations. -/
theorem bpy_rate (w : rw_marked Q e o f M D P) (hq : rc_count Q e o q) (nq : ¬ SameRow Q q o)
    (two : IntrinsicSum Q e e r) (rq : Within Q e o r q)
    (pow : rpow_at Q e o q k b) : Within Q e o k b := by
  refine rpow_induct pow (fun k b => Within Q e o k b) ?_ ?_
  · intro k b ko be
    exact ⟨e,count_one w,an_swap w ((rc_add_zero w ko).mpr (am_rev be))⟩
  intro k j b t prev ih kj qb
  have hb := bmo_count w hq prev
  have nb := bmo_live w nq prev
  obtain ⟨u,bb⟩ := (an_group w).reversible.toProbeSum.total b b
  have rb := (ri_double w two).mpr bb
  exact within_trans w (bds_harmonic_add w ih (be_pos w hb nb) kj bb)
    (be_mono w hb rq (aq_comm w rb (cd_axis w hb)) (aq_comm w qb (cd_axis w hb)))

/-- From the k-th pair onwards every endpoint loses at least
    q^k times its own index, on every layer up to J. -/
theorem bpy_every (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (blank : BUCoeff Q e o A B h p o) (hr : CountPrime Q e o r) (cut : CountDvd Q e o r h)
    (pp : am_mul Q e o p p d) (rr : am_mul Q e o r r l)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hJ : rc_count Q e o J) (nJ : ¬ SameRow Q J o) (ij : Within Q e o i J)
    (ii : am_mul Q e o J J q)
    (gap : ∃ t, rc_count Q e o t ∧ IntrinsicSum Q q q t ∧ Within Q e o t p)
    (dk : rpow_at Q e o d k a) (qk : rpow_at Q e o q k b)
    (da : am_mul Q e o d a n) (nn : IntrinsicSum Q n n t)
    (hm : rc_count Q e o m) (tm : Within Q e o t m)
    (loss : BClLoss Q e o G m y z c) (mb : am_mul Q e o m b u) :
    Within Q e o u c := by
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have hd := count_mul w hp.1 hp.1 pp
  have nd := aq_live w pp hp.2.1 hp.2.1
  have ha := bmo_count w hd dk
  have na := bmo_live w nd dk
  have hb := bmo_count w (count_mul w hJ hJ ii) qk
  obtain ⟨x,ax⟩ := (bmag_size_data w data).1 a ha na
  have bx := bpy_stack w hA hB mask hp keep blank hr cut pp rr path hJ nJ ij ii gap dk qk ax
  exact bpy_loss w data hd nd (bpy_flip w hA hB mask hp keep blank hr cut pp rr path hJ nJ ij ii gap)
    hb hm ha na da nn tm ax bx loss mb

#print axioms bpy_rate
#print axioms bpy_every
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
