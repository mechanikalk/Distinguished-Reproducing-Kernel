import HYAdd
import HYCore

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}
variable {α : Type} {I : α → Prop} {F : (α → X → Prop) → X → Prop}
variable {R : (α → X) → (α → X) → Prop} {φ ρ : α → X}
variable {N U V W B C E Y Z : (X × (α → X)) × (X × (α → X))}
variable {A A' B' : X × (α → X)}
variable {S : X → Prop} {G : (X → X → Prop) → X → Prop}

/-- The component at a signed value tested against any valid table.
    Keep the mode and the projected column inside the existential. -/
def HYTerm (Q : X → X → Prop) (e o : X) {α : Type} (F : (α → X → Prop) → X → Prop)
    (R : (α → X) → (α → X) → Prop) (N B : (X × (α → X)) × (X × (α → X))) (h t : X) : Prop :=
  ∃ U V E, HMEigen Q e o F R (HMCore Q e o F R N) h U V ∧ HWPart Q e o F N U E ∧
    HTPair Q e o F E B t

theorem hy_term (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (seed : HOSpace Q e o F R N)
    (one : HYTerm Q e o F R N B h x) (two : HYTerm Q e o F R N B h y) :
    SameRow Q x y := by
  obtain ⟨_,_,_,ev,part,eb⟩ := one
  obtain ⟨_,_,_,other,more,cb⟩ := two
  exact hk_pair_change w idx (hw_same w idx (ho_valid seed) (ho_valid other.1.1.1)
    (hw_exchange w idx seed ev other part) more) eb cb

/-- The same table must add every reading. No sum of tables occurs
    in the assumptions on the family. -/
def HYSum (Q : X → X → Prop) (e o : X) {α : Type} (F : (α → X → Prop) → X → Prop)
    (R : (α → X) → (α → X) → Prop) (N : (X × (α → X)) × (X × (α → X)))
    (G : (X → X → Prop) → X → Prop) (W : (X × (α → X)) × (X × (α → X))) : Prop :=
  HMCore Q e o F R N W ∧ ∀ B, HTValid Q e B →
    (∃ t, G (HYTerm Q e o F R N B) t) ∧
    ∀ x y, HTPair Q e o F W B x → G (HYTerm Q e o F R N B) y → SameRow Q x y

theorem hy_unique (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (one : HYSum Q e o F R N G U) (two : HYSum Q e o F R N G V) :
    HKSame Q e o I U V := by
  have ru := ho_valid one.1.1
  have rv := ho_valid two.1.1
  obtain ⟨_,uu⟩ := ht_pair_total w idx ru ru
  obtain ⟨_,vv⟩ := ht_pair_total w idx rv rv
  obtain ⟨_,uv⟩ := ht_pair_total w idx ru rv
  obtain ⟨_,vu⟩ := ht_pair_total w idx rv ru
  obtain ⟨_,u⟩ := (one.2 U ru).1
  obtain ⟨_,v⟩ := (one.2 V rv).1
  exact hm_two_tests w idx uu vv uv vu
    (am_trans ((one.2 U ru).2 _ _ uu u) (am_rev ((two.2 U ru).2 _ _ vu u)))
    (am_trans ((two.2 V rv).2 _ _ vv v) (am_rev ((one.2 V rv).2 _ _ uv v)))

theorem hy_insert (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (seed : HOSpace Q e o F R N) (prev : HYSum Q e o F R N G W)
    (ev : HMEigen Q e o F R (HMCore Q e o F R N) h U V) (part : HWPart Q e o F N U B)
    (core : HMCore Q e o F R N Y) (plus : HYPlus Q e o F W B Y) :
    HYSum Q e o F R N (SumNext Q G h) Y := by
  refine ⟨core,?_⟩
  intro C rc
  obtain ⟨b,bc⟩ := ht_pair_total w idx part.1 rc
  obtain ⟨_,wc⟩ := ht_pair_total w idx (ho_valid prev.1.1) rc
  obtain ⟨s,old⟩ := (prev.2 C rc).1
  have term : HYTerm Q e o F R N C h b := ⟨_,_,_,ev,part,bc⟩
  constructor
  · obtain ⟨_,sum⟩ := (an_group w).reversible.toProbeSum.total s b
    exact ⟨_,_,_,old,term,sum⟩
  rintro x y yc ⟨_,_,former,j,last⟩
  exact (an_group w).single ((ag_rows w ((prev.2 C rc).2 _ _ wc former)
    (hy_term w idx seed term j) am_refl).mp (plus _ rc _ _ _ wc bc yc)) last

#print axioms HYTerm
#print axioms hy_term
#print axioms HYSum
#print axioms hy_unique
#print axioms hy_insert
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
