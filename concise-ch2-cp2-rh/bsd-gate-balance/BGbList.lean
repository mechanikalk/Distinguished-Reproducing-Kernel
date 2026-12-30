import BGbGate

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

/-- Split the list and the affine grid at their common hits. The
    missing part vanishes exactly when every entry is a point. -/
theorem bgb_list (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (ar : Box Q e o A r) (br : Box Q e o B r)
    (mask : BUMask Q e o A B h) (hp : CountPrime Q e o p)
    (wide : BCeWide Q e o r p) (list : BCeList Q e o r j F) :
    ∃ l, rc_count Q e o l ∧ Within Q e o l j ∧ BGbSplit Q e o A B p l F ∧
      (SameRow Q j l ↔ ∀ x y, F x y → BUPoint Q e o A B x y) := by
  have hA := be_integer w ar
  have hB := be_integer w br
  obtain ⟨N,grid,hN,_⟩ := ((bu_reading w hA hB mask).2.1 p hp).1
  obtain ⟨m,c,u,pp,all,ce⟩ := id grid
  obtain ⟨k,marks,test⟩ := bce_marks w hr hp wide pp list
  obtain ⟨l,a,_,s,both,rest,la,_⟩ := bqt_split (C:=BVMarked Q e o p F) w all
    (fun t _ => test t)
  obtain ⟨i,b,_,v,also,miss,ib,_⟩ := bqt_split (C:=BUHit Q e o A B p) w marks
    (fun _ seen => bu_decide w hA hB hp seen.1)
  have same := count_read_unique w
    (T:=fun t => BUHit Q e o A B p t ∧ BVMarked Q e o p F t)
    (U:=fun t => BVMarked Q e o p F t ∧ BUHit Q e o A B p t)
    (fun _ _ _ _ xy => ⟨fun hit =>
      ⟨bce_mark_move w hit.2 xy,bu_hit_move w hit.1 am_refl xy⟩,
      fun hit => ⟨bu_hit_move w hit.2 am_refl (am_rev xy),bce_mark_move w hit.1 (am_rev xy)⟩⟩)
    both also am_refl
  have lb := (ag_rows w same.1 am_refl am_refl).mpr ib
  obtain ⟨d,ae⟩ := (an_group w).reversible.toProbeSum.total a e
  refine ⟨l,(count_read_counts w both).2.1,⟨b,(count_read_counts w miss).2.1,lb⟩,
    ⟨a,s,d,N,⟨m,pp,rest⟩,(count_read_counts w rest).2.1,ae,
      bp_swap w (an_swap w la) ce ae,grid,hN,roc_live w (count_read_counts w all).2.1 ce⟩,?_⟩
  refine Iff.trans ?_ (bce_zero w hr ar br hp wide pp list miss)
  exact ⟨fun jl => (an_group w).cancel lb
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) l).2 jl,
    fun bo => am_rev ((rc_add_zero w bo).mp lb)⟩

#print axioms bgb_list
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
