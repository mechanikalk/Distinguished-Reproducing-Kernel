import BEReturn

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

/-- At a common multiple l, v records the negative contribution of x at d
    in units of 1/l. A nonnegative x contributes zero. -/
def BACharge (Q : X → X → Prop) (e o : X) (F : X → X → Prop) (l d v : X) : Prop :=
  rc_count Q e o v ∧ ∃ x, F d x ∧
    ((rc_count Q e o x ∧ SameRow Q v o) ∨
      ∃ y z, am_mul Q e o l x y ∧ am_mul Q e o d v z ∧ IntrinsicSum Q y z o)

/-- Only the finite prefix being measured has to divide l. -/
def BACovers (Q : X → X → Prop) (e o n l : X) : Prop :=
  ∀ d, rc_count Q e o d → ¬ SameRow Q d o → Within Q e o d n → CountDvd Q e o d l

theorem ba_supply (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (hn : rc_count Q e o n) (hl : rc_count Q e o l)
    (cover : BACovers Q e o n l) : ∃ s, BOScan Q e o (BACharge Q e o F l) o n s := by
  refine rc_induct hn (fun i => BACovers Q e o i l →
    ∃ s, BOScan Q e o (BACharge Q e o F l) o i s)
    (fun _ io _ => ⟨o,bo_start io am_refl⟩) ?_ cover
  intro i d hi ih id' all
  have hd := rc_succ hi id'
  have nd := roc_live w hi id'
  obtain ⟨s,scan⟩ := ih (fun a ha na ai =>
    all a ha na (within_trans w ai ⟨e,count_one w,id'⟩))
  obtain ⟨x,dx⟩ := data.1 d hd nd
  obtain ⟨v,dv⟩ : ∃ v, BACharge Q e o F l d v := by
    rcases data.2.1 d x hd nd dx with hx|⟨a,ha,ax⟩
    · exact ⟨o,rc_null am_refl,x,dx,.inl ⟨hx,am_refl⟩⟩
    obtain ⟨q,hq,dq⟩ := all d hd nd (bo_inside w)
    obtain ⟨v,hv,qa⟩ := cd_mul w hq ha
    obtain ⟨z,_,dv⟩ := cd_mul w hd hv
    obtain ⟨y,lx,_⟩ := am_total w (cd_axis w hl) x
    exact ⟨v,hv,x,dx,.inr ⟨y,z,lx,dv,ag_distrib w (an_swap w ax) lx
      (am_compose w dq qa dv) (am_zero_right w (cd_axis w hl))⟩⟩
  obtain ⟨t,sv⟩ := (an_group w).reversible.toProbeSum.total s v
  exact ⟨t,bo_next hi scan id' (.inl ⟨cd_zero w hd am_refl,v,dv,sv⟩)⟩

theorem ba_count (w : rw_marked Q e o f M D P)
    (scan : BOScan Q e o (BACharge Q e o F l) o n s) : rc_count Q e o s := by
  refine scan (fun _ v => rc_count Q e o v) (fun _ _ _ vo => rc_null vo) ?_
  rintro _ _ _ _ _ ih _ (⟨_,_,dv,sv⟩|⟨_,eq⟩)
  · exact count_add w ih dv.1 sv
  exact count_move w ih eq

#print axioms BACharge
#print axioms BACovers
#print axioms ba_supply
#print axioms ba_count
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
