import BQrRemove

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

/-- At the very first possible prime spacing the old total is the
    unit. The preceding part of this same scan is blank. -/
theorem bqr_first (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (unit : G e e)
    (hp : CountPrime Q e o p) (rp : IntrinsicSum Q r e p)
    (read : BOScan Q e o (BLAt Q e o G
      (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) F) p) o p v) :
    ∃ x, F p x ∧ SameRow Q x v := by
  obtain ⟨a,u,_,old,ap,step⟩ := (bo_cases read).resolve_left (fun bad => hp.2.1 bad.1)
  have ar := rc_injective w ap rp am_refl
  have uo : SameRow Q u o := by
    refine bk_zero w (F := fun _ y => SameRow Q y o) (fun _ _ _ _ h => h)
      (bqr_scan w ?_ old)
    rintro d y _ _ da ⟨b,c,db,_,bc⟩
    have dr := within_trans w da ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr ar⟩
    exact (am_zero w bc).mpr (.inl (db.resolve_left (fun h => h.1.2 dr)).2)
  obtain ⟨_,y,⟨x,b,px,pb,xb⟩,uy⟩ :=
    step.resolve_right (fun no => no.1 (cd_zero w hp.1 am_refl))
  have large := read_no_back w ⟨e,count_one w,am_one_live w,rp⟩
  have px' := (px.resolve_right (fun no => no.1 ⟨hp,large⟩)).2
  have po : IntrinsicSum Q p o p := (rc_add_zero w am_refl).mpr am_refl
  have ob := bk_single w data unit hp.1 hp.2.1 (rc_null am_refl)
    ⟨p,hp.1,hp.2.1,an_swap w po⟩ po pb
  have eb := (rc_add_zero w am_refl).mp (an_swap w ob)
  have yx := am_congr w (aq_comm w xb (cd_axis w (count_move w (count_one w) eb)))
    am_one_left (am_rev eb) am_refl
  exact ⟨x,px',am_trans (am_rev yx) ((rc_add_zero w uo).mp (an_swap w uy))⟩

#print axioms bqr_first
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
