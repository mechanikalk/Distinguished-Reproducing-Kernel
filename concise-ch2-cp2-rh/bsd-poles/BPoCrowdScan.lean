import BPoParity

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P F V : X → X → Prop}
variable {e o f r s A B : X}

/-- Each fresh position consumes one available label or meets a position
    that consumed the same row. Retain that earlier witness whenever a
    label is removed. Neither a choice function nor uniqueness is needed. -/
theorem bpo_crowd_scan (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (rs : IntrinsicSum Q r e s)
    (list : BVList Q e o A B s F)
    (pick : ∀ x y, F x y → ∃ t, rc_count Q e o t ∧ ¬ SameRow Q t o ∧
      Within Q e o t r ∧ V x t) :
    ∃ x y u v t k, F x y ∧ F u v ∧ ¬ SameRow Q x u ∧ SameRow Q t k ∧ V x t ∧ V u k := by
  have full : ∃ l, CountRead Q e o (rc_count Q e o) r r l := by
    refine rc_induct hr (fun i => ∃ l, CountRead Q e o (rc_count Q e o) i i l)
      (fun _ io => ⟨o,count_read_start io io am_refl⟩) ?_
    rintro i j hi ⟨l,read⟩ ij
    obtain ⟨m,lj⟩ := (an_group w).reversible.toProbeSum.total l j
    exact ⟨m,count_read_next hi read ij (.inl ⟨rc_succ hi ij,ij,lj⟩)⟩
  let pair := ∃ x y u v t k, F x y ∧ F u v ∧ ¬ SameRow Q x u ∧
    SameRow Q t k ∧ V x t ∧ V u k
  let rest := fun (i : X) (G : X → X → Prop) =>
    ∃ (H : X → Prop) (b l : X), CountRead Q e o H r b l ∧ IntrinsicSum Q i b r ∧
      (∀ a c, H a → SameRow Q a c → H c) ∧
      ∀ a, rc_count Q e o a → H a ∨ ∃ u v k, G u v ∧ SameRow Q a k ∧ V u k
  have result : pair ∨ rest s F := by
    refine list (fun i G => (∀ u v, G u v → F u v) → pair ∨ rest i G)
      ?_ ?_ (fun _ _ h => h)
    · intro i io _
      obtain ⟨l,read⟩ := full
      exact .inr ⟨rc_count Q e o,r,l,read,an_swap w ((rc_add_zero w io).mpr am_refl),
        fun _ _ => count_move w,fun _ ha => .inl ha⟩
    intro i j G x y ih ij _ fresh carry
    have point := carry x y (.inr ⟨am_refl,am_refl⟩)
    rcases ih (fun a b h => carry a b (.inl h)) with done'|⟨H,b,l,scan,ib,move,prior⟩
    · exact .inl done'
    obtain ⟨t,ht,nt,tr,xt⟩ := pick x y point
    rcases prior t ht with free|⟨u,v,k,uv,tk,uk⟩
    · obtain ⟨a,m,next,ab⟩ := bt_take w scan move ⟨ht,nt,tr,free⟩
      refine .inr ⟨_,a,m,next,defect_assoc w ij (an_swap w ab) ib,?_,?_⟩
      · exact fun h z hh hz => ⟨move h z hh.1 hz,fun zt => hh.2 (am_trans hz zt)⟩
      intro h hh
      rcases hs_row_cases w h t with eq|ne
      · exact .inr ⟨x,y,t,.inr ⟨am_refl,am_refl⟩,eq,xt⟩
      rcases prior h hh with hit|⟨u,v,k,uv,hk,uk⟩
      · exact .inl ⟨hit,ne⟩
      exact .inr ⟨u,v,k,.inl uv,hk,uk⟩
    exact .inl ⟨x,y,u,v,t,k,point,carry u v (.inl uv),fresh u v uv,tk,xt,uk⟩
  rcases result with hit|⟨_,b,_,scan,sb,_⟩
  · exact hit
  exact (read_no_back w ⟨e,count_one w,am_one_live w,rs⟩
    ⟨b,(count_read_counts w scan).2.1,sb⟩).elim

#print axioms bpo_crowd_scan
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
