import BIvOrdered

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

/-- The mask obtained by evaluating the equation twice is the same
    for every divisibility test. The projected row can be presented
    with either representative. -/
theorem biv_project (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (other : BUMask Q e o A B g)
    (out : BOData Q e o F) (one : F e e)
    (rule : BBEdges Q e o g (BBLabel Q e o f K L A B) F) :
    BOAgree Q e o (BUCoeff Q e o A B h) F := by
  obtain ⟨hh,_,all⟩ := (bu_mask w hA hB).2 h mask
  have hg := all g other
  have edges : BBEdges Q e o h (BBLabel Q e o f K L A B) F := by
    intro p m n x y z hp hm nm pm nx my stride
    have pair := rule p m n x y z hp hm nm pm nx my stride
    exact ⟨fun ph => pair.1 (cd_move w ph am_refl hg),
      fun keep => pair.2 (fun pg => keep (cd_move w pg am_refl (am_rev hg)))⟩
  have same := ((bb_projection w kc lc hA hB hh).2.2.2.2 F out one edges).1
  exact fun _ _ _ hi ni left right => am_rev (same _ _ _ hi ni right left)

/-- Once both readings use the same normalized input, agreement
    at any single prime determines the pass count, even if that
    prime was omitted. -/
theorem biv_prime (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F) (out : BOData Q e o H)
    (first : F e e) (second : H e e) (eq : BOAgree Q e o F H)
    (left : BORepeat Q e o F i G) (right : BORepeat Q e o H j I)
    (hp : CountPrime Q e o p) (px : G p x) (py : I p y) :
    SameRow Q x y ↔ SameRow Q i j := by
  obtain ⟨u,pu⟩ := src.1 p hp.1 hp.2.1
  obtain ⟨v,pv⟩ := out.1 p hp.1 hp.2.1
  have uv := eq p u v hp.1 hp.2.1 pu pv
  have ui := bo_prime w src first left hp pu px
  have uj := (ag_rows w (am_rev uv) am_refl am_refl).mp (bo_prime w out second right hp pv py)
  exact ⟨(an_group w).cancel ui uj,fun ij =>
    (an_group w).single ((ag_rows w am_refl ij am_refl).mp ui) uj⟩

/-- The same ordered list and span work, with the same ordinary
    and cleared totals. All signs and empty endpoints are included. -/
theorem biv_exact (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (out : BOData Q e o G) (eq : BOAgree Q e o F G) :
    (∀ n x, BOTotal Q e o F n x ↔ BOTotal Q e o G n x) ∧
    (∀ l n x, BOTotal Q e o (BSpSlice Q e o F l) n x ↔
      BOTotal Q e o (BSpSlice Q e o G l) n x) ∧
    ∀ n t C H, (BSgBuild Q e o A B n t F C H ↔ BSgBuild Q e o A B n t G C H) ∧
      (BSgFit Q e o A B H F ↔ BSgFit Q e o A B H G) := by
  have rev : BOAgree Q e o G F := fun _ _ _ hi ni left right =>
    am_rev (eq _ _ _ hi ni right left)
  have a := biv_copy_total w out eq
  have b := biv_copy_total w data rev
  exact ⟨fun n x => ⟨a.1 n x,b.1 n x⟩,fun l n x => ⟨a.2 l n x,b.2 l n x⟩,
    fun _ _ _ _ => ⟨⟨biv_build w data out eq,biv_build w out data rev⟩,
      ⟨biv_fit w data eq,biv_fit w out rev⟩⟩⟩

#print axioms biv_project
#print axioms biv_prime
#print axioms biv_exact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
