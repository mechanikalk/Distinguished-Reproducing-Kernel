import BRvStable
import BRvFirst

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

/-- The joint test and the single-step test of a row at the original
    depths. Uniformity includes the short interval after every late cut. -/
def BRvRead (Q : X → X → Prop) (e o i : X) (F G : X → X → Prop) : Prop :=
  (BOThin Q e o G ↔ BOFades Q e o F i) ∧
  (BRvSaving Q e o G → BRvUniform Q e o G) ∧
  (BRvUniform Q e o G → BOFades Q e o F i) ∧
  ∀ l, IntrinsicSum Q i e l →
    (BOThin Q e o (BODiv Q e o G) ↔ BOFades Q e o F l) ∧
    (BOFades Q e o F i →
      (BOFades Q e o F l ↔ BCnZero Q e o G ∧ BRvStable Q e o G)) ∧
    (BRvUniform Q e o G → (BOFades Q e o F l ↔ BCnZero Q e o G)) ∧
    (BCnAverage Q e o G ∧ BRvStable Q e o G ↔ BOFades Q e o F i ∧ BOFades Q e o F l)

theorem brv_read (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (transfer : ∀ j k, rc_count Q e o j → IntrinsicSum Q i j k →
      (BOFades Q e o G j ↔ BOFades Q e o F k)) : BRvRead Q e o i F G := by
  have same : BOAgree Q e o G G := fun n _ _ hn nn => data.2.2 n n _ _ hn nn am_refl
  have here := (bo_replace w data data same (bo_begin (n:=o) am_refl) am_refl).symm.trans
    (transfer o i (rc_null am_refl) ((rc_add_zero w am_refl).mpr am_refl))
  refine ⟨here,fun bound => brv_uniform w data ((brv_magnify w).mp bound),
    fun uniform => here.mp (brv_uniform_thin w data uniform),?_⟩
  intro l il
  have step := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  have next := (bo_replace w data data same (bo_more (bo_begin am_refl) step) am_refl).symm.trans
    (transfer e l (count_one w) il)
  refine ⟨next,fun now => next.symm.trans (brv_adjacent w data (here.mpr now)),?_,?_⟩
  · intro uniform
    exact next.symm.trans ⟨bcn_adjacent w data (brv_uniform_thin w data uniform),
      fun zero => (brv_stable w data zero).mpr (brv_stable_of_uniform w uniform)⟩
  constructor
  · rintro ⟨avg,stable⟩
    obtain ⟨thin,zero⟩ := (brv_mean w data).mp avg
    exact ⟨here.mp thin,next.mp ((brv_stable w data zero).mpr stable)⟩
  rintro ⟨now,more⟩
  have thin := here.mpr now
  obtain ⟨zero,stable⟩ := (brv_adjacent w data thin).mp (next.mpr more)
  exact ⟨(brv_mean w data).mpr ⟨thin,zero⟩,stable⟩

theorem brv_layer (w : rw_marked Q e o f M D P) (src : BOData Q e o F)
    (path : BORepeat Q e o F i G) : BRvRead Q e o i F G :=
  brv_read w (bo_layer w src path).2 (fun _ _ hj ij => (bsp_split w src path hj ij).symm)

theorem brv_slice (w : rw_marked Q e o f M D P)
    (active : BSlActive Q e o F G i d a)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) (dt : CountDvd Q e o d t) :
    BRvRead Q e o i F (BSlSlice Q e o d t G) := by
  obtain ⟨dst,_,transfer,_⟩ := active.2.2.2.2 t ht nt dt
  exact brv_read w dst transfer

theorem brv_gap (w : rw_marked Q e o f M D P)
    (read : BMoRead Q e o n d t i l F H G) (ni : ¬ SameRow Q i o) :
    BRvRead Q e o l F (BMoGap Q e o n d t G) := by
  obtain ⟨dst,_,_,_,_,_,_,_,_,_,_,transfer⟩ := read
  exact brv_read w dst (transfer ni)

#print axioms BRvRead
#print axioms brv_read
#print axioms brv_layer
#print axioms brv_slice
#print axioms brv_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
