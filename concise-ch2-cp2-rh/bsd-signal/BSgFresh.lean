import BSgFit
import BSgMany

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

/-- For each old signed point, exhibit a fitted list in C containing
    that point which loses its fit on insertion. No depth is supplied. -/
def BSgFresh (Q : X → X → Prop) (e o A B : X) (C : X → Prop)
    (G : X → X → Prop) (x y : X) : Prop :=
  ∀ a b, C a → BUPoint Q e o A B a b →
    ∃ k H, BCuList Q e o A B k H ∧ (∀ u v, H u v → C u) ∧ H a b ∧
      BSgFit Q e o A B H G ∧ ¬ BSgFit Q e o A B (BVInsert Q H x y) G

theorem bsg_duplicate (w : rw_marked Q e o f M D P)
    (marks : BCuList Q e o A B i H) (hit : H x y) :
    BSgFit Q e o A B (BVInsert Q H x y) G ↔ BSgFit Q e o A B H G := by
  constructor
  · intro fit
    refine bv_map fit ?_
    rintro _ _ ⟨c,N,tally,ce,read⟩
    exact ⟨c,N,(bsg_same_tally w marks hit).mp tally,ce,read⟩
  intro fit
  refine bv_map fit ?_
  rintro _ _ ⟨c,N,tally,ce,read⟩
  exact ⟨c,N,(bsg_same_tally w marks hit).mpr tally,ce,read⟩

theorem bsg_outside (w : rw_marked Q e o f M D P) (pt : BUPoint Q e o A B x y)
    (new : BSgFresh Q e o A B C G x y) : ¬ C x := by
  intro hit
  obtain ⟨_,_,marks,_,yes,fit,no⟩ := new x y hit pt
  exact no ((bsg_duplicate w marks yes).mpr fit)

/-- Every nonempty predecessor has enough distinct marks at any one
    requested depth, irrespective of the length of the predecessor. -/
theorem bsg_supply (w : rw_marked Q e o f M D P) (reach : BInReach Q e o A B n t)
    (chain : BUChain Q e o A B i C) (hj : rc_count Q e o j) (ca : C a) :
    ∃ H, BCuList Q e o A B j H ∧ ∀ u v, H u v → C u := by
  refine (chain (fun k I => BUChain Q e o A B k I ∧
    (I a → ∃ H, BCuList Q e o A B j H ∧ ∀ u v, H u v → I u)) ?_ ?_).2 ca
  · exact fun _ io => ⟨bu_begin io,fun bad => bad.elim⟩
  rintro k l I x ⟨prior,_⟩ kl pt free
  obtain ⟨H,marks,_,_,_,_,all⟩ := bsg_many w reach (bu_closed w prior).2 hj pt free
  exact ⟨bu_more prior kl pt free,fun _ => ⟨H,marks,fun u v hit => (all u v hit).1⟩⟩

theorem bsg_fresh (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) j G)
    (nj : ¬ SameRow Q j o) (reach : BInReach Q e o A B n t)
    (chain : BUChain Q e o A B i C) (pt : BUPoint Q e o A B x y) :
    BSgFresh Q e o A B C G x y ↔ ¬ C x := by
  refine ⟨bsg_outside w pt,?_⟩
  intro outside a b ca pa
  have old := (bu_closed w chain).2
  have hj := (bo_layer w (bu_reading w hA hB mask).1 path).1
  obtain ⟨H,marks,sub⟩ := bsg_supply w reach chain hj ca
  obtain ⟨F,list,inside,hit⟩ := bsg_include w old marks sub nj pa ca
  refine ⟨j,F,list,inside,hit,(bsg_fit w hA hB mask nh list path).mpr am_refl,?_⟩
  obtain ⟨k,jk⟩ := (an_group w).reversible.toProbeSum.total j e
  have next := bcu_insert list jk pt
    (fun u v uv xu _ => outside (old.2.1 u x (inside u v uv) (am_rev xu)))
  intro fit
  have kj := (bsg_fit w hA hB mask nh next path).mp fit
  exact am_one_live w ((an_group w).cancel jk ((rc_add_zero w
    (show SameRow Q o o from am_refl)).mpr (am_rev kj)) am_refl)

#print axioms BSgFresh
#print axioms bsg_duplicate
#print axioms bsg_outside
#print axioms bsg_supply
#print axioms bsg_fresh
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
