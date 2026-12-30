import BYvModel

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
variable {L : X}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- One fixed loss multiplier on intervals of any prescribed length.
    The residual magnitude x and loss c come from the same reading. -/
def BYwCross (Q : X → X → Prop) (e o : X) (G : X → X → Prop) : Prop :=
  ∃ k, rc_count Q e o k ∧ ¬ SameRow Q k o ∧
    ∀ m b l, rc_count Q e o m → ¬ SameRow Q m o → rc_count Q e o b → rc_count Q e o l →
      ∃ n r, rc_count Q e o n ∧ Smaller Q e o b n ∧ IntrinsicSum Q n l r ∧
        ∀ t a x c, rc_count Q e o t → Within Q e o n t → Within Q e o t r →
          BClLoss Q e o G t a x c →
          ∃ z u v y, am_mul Q e o t t z ∧ am_mul Q e o k c u ∧
            am_mul Q e o m x v ∧ am_mul Q e o k v y ∧
            Within Q e o y z ∧ Within Q e o z u ∧ Within Q e o v c

/-- A later fade supplies one interval at the combined magnification k m.
    Reducing that same bound to k pays for the loss on the entire interval. -/
theorem byw_cross (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (tail : BYqTail Q e o G) (fade : BOFades Q e o G j) :
    BYwCross Q e o G := by
  obtain ⟨_,_,_,d,_,g,_,hd,nd,_,_,hg,ng,_,all⟩ := tail
  obtain ⟨p,two⟩ := (an_group w).reversible.toProbeSum.total e e
  obtain ⟨k,hk,gp⟩ := cd_mul w hg (rc_succ (count_one w) two)
  have nk := aq_live w gp ng (ri_two_live w two)
  refine ⟨k,hk,nk,?_⟩
  intro m b l hm nm hb hl
  obtain ⟨i,hi,km⟩ := cd_mul w hk hm
  obtain ⟨q,hq,after⟩ := bb_middle_after w hd hb
  obtain ⟨n,r,hn,qn,nl,run⟩ := bcr_run w data (bcr_descend w data fade)
    (bex_descend w data fade) i q l hi (aq_live w km nk nm) hq hl
  obtain ⟨dq,bq,_⟩ := after q (bo_inside w)
  refine ⟨n,r,hn,bh_then w bq qn,nl,?_⟩
  obtain ⟨s,hs,_,qs⟩ := qn
  have dn := within_trans w dq ⟨s,hs,qs⟩
  intro t a x c ht nt tr loss
  have dt := within_trans w dn nt
  have live : ¬ SameRow Q t o := by
    obtain ⟨h,hh,dh⟩ := dt
    intro eq
    exact nd (ro_proper w (roc_nonnegative w hd) (roc_nonnegative w hh)
      ((ag_rows w am_refl am_refl eq).mp dh)).1
  obtain ⟨z,h,tt,ga,zh⟩ := all t a ht dt loss.1
  have hz := count_mul w ht ht tt
  obtain ⟨j,_,mz⟩ := cd_mul w hm hz
  have zj := bmo_mul w (count_one w) hz (be_pos w hm nm) (bo_inside w) am_one_left mz
  have small : ∀ u y, BOTotal Q e o G t u → am_mul Q e o k u y → Box Q e o y z := by
    intro u y read ky
    obtain ⟨v,iu,_⟩ := am_total w (cd_axis w hi) u
    have hu := (bo_sum_data w (bo_sum_data w data)).2.1 t u ht live read
    exact be_drop w hm nm hz (whole_mul w (.inl hk) hu ky)
      (bhc_assoc w (aq_comm w km (cd_axis w hm)) ky iu) mz
      (be_extent w zj (run t u v z ht nt tr read iu tt))
  obtain ⟨u,_,kc,_,zu,_⟩ := bmd_pay w hg ng two gp loss ga zh small
  obtain ⟨_,⟨hx,h',read,sgn⟩,hc,_⟩ := loss
  obtain ⟨v,hv,mx⟩ := cd_mul w hm hx
  obtain ⟨y,_,ix⟩ := cd_mul w hi hx
  obtain ⟨a',ih,_⟩ := am_total w (cd_axis w hi) h'
  have box := run t h' a' z ht nt tr read ih tt
  have yz : Within Q e o y z := by
    rcases sgn with eq|neg
    · exact bk_upper w (bo_box w (am_congr w ih ix am_refl eq) box)
    exact bk_upper w (be_neg w (ag_distrib w (an_swap w neg) ih ix
      (am_zero_right w (cd_axis w hi))) box)
  have kv := bhc_assoc w km mx ix
  exact ⟨z,u,v,y,tt,kc,mx,kv,yz,zu,be_order w hk nk hv hc kv kc (within_trans w yz zu)⟩

/-- Taking the zero-length interval beyond zero already witnesses
    positive loss. Its finite prefix contains an actual negative entry. -/
theorem byw_cross_hit (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (cross : BYwCross Q e o G) :
    ∃ d x, rc_count Q e o d ∧ ¬ SameRow Q d o ∧ G d x ∧ Smaller Q e o x o := by
  obtain ⟨k,_,_,run⟩ := cross
  obtain ⟨n,r,hn,lt,nl,all⟩ := run e o o (count_one w) (am_one_live w)
    (rc_null am_refl) (rc_null am_refl)
  have nn : ¬ SameRow Q n o := fun no => read_no_back w lt
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr no⟩
  obtain ⟨a,x,c,loss⟩ := bcl_exact w data hn nn
  obtain ⟨z,t,_,_,sq,kc,_,_,_,⟨i,hi,zi⟩,_⟩ :=
    all n a x c hn (bo_inside w) ⟨o,rc_null am_refl,nl⟩ loss
  have nc : ¬ SameRow Q c o := fun co => aq_live w sq nn nn
    (ro_proper w (roc_nonnegative w (count_mul w hn hn sq)) (roc_nonnegative w hi)
      ((ag_rows w am_refl am_refl ((am_zero w kc).mpr (.inr co))).mp zi)).1
  obtain ⟨d,y,hd,nd,_,dy,neg⟩ := bmd_extract_cut w data hn nn loss nc
  exact ⟨d,y,hd,nd,dy,neg⟩

#print axioms BYwCross
#print axioms byw_cross
#print axioms byw_cross_hit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
