import BDvLayers
import BDvFlat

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

/-- Compare the two actual totals throughout a growing interval.
    The start is selected before the offset and the representatives. -/
def BDvRuns (Q : X → X → Prop) (e o : X) (G H : X → X → Prop) : Prop :=
  ∀ m C c, rc_count Q e o m → ¬ SameRow Q m o → rc_count Q e o C → ¬ SameRow Q C o →
    rc_count Q e o c → ∃ n r l, rc_count Q e o n ∧ Smaller Q e o c n ∧
      BWnRoot Q e o n r ∧ am_mul Q e o C r l ∧
      ∀ j t x y d u z, rc_count Q e o j → Within Q e o j l → IntrinsicSum Q n j t →
        BOTotal Q e o G t x → BOTotal Q e o H t y → IntrinsicSum Q x d y →
        am_mul Q e o m d u → am_mul Q e o t t z → Box Q e o u z

theorem bdv_runs (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o)
    (left : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (right : BORepeat Q e o (BUCoeff Q e o A B h) j H)
    (ij : Within Q e o i j) (jk : Within Q e o j k)
    (fade : BOFades Q e o (BUCoeff Q e o A B h) k) : BDvRuns Q e o G H := by
  have src := (bu_reading w hA hB mask).1
  have data := (bo_layer w src left).2
  have out := (bo_layer w src right).2
  obtain ⟨R,row,sub⟩ := bge_sub w out data
  have add : BGeAdd Q e o G R H :=
    fun n x y z hn nn nx ny nz => an_swap w (sub n y x z hn nn ny nx nz)
  obtain ⟨small,recur⟩ := bdv_layers w src left right row add ij jk fade
  have flat := bdv_flat w data row out add (bdv_local w hA hB mask nh left fade)
    (bdv_local w hA hB mask nh right fade)
  intro m C c hm nm hC nC hc
  obtain ⟨n,r,l,hn,cn,root,Cr,run⟩ := bwn_runs w row flat small recur m C c hm nm hC nC hc
  refine ⟨n,r,l,hn,cn,root,Cr,?_⟩
  intro a t x y d u z ha al nt tx ty xd md sq
  have ht := count_add w hn ha nt
  obtain ⟨v,read⟩ := bo_exists w (bo_sum_data w row) (rc_null am_refl) ht
  have vd := (an_group w).cancel (bpg_total_add w data row out add t x v y ht tx read ty) xd am_refl
  exact run a t v u z ha al nt read (am_move w md am_refl (am_rev vd) am_refl) sq

#print axioms BDvRuns
#print axioms bdv_runs
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
