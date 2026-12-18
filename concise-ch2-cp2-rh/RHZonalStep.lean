import RHBandReturn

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

variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool} {A B C E F G U V W Z : X × X}
variable {R S : (X × X) → (X × X) → Prop} {T : X → X → Prop}


/-- The coefficient equation at count j and its successor k.
    The auxiliary values are r = j+2, t = jr, q = t-l, u = qa, v = kr. -/
def ZStep (Q : X → X → Prop) (e o l j k a b : X) :=
  ∃ r t q u v, IntrinsicSum Q j e k ∧ IntrinsicSum Q k e r ∧
    am_mul Q e o j r t ∧ IntrinsicSum Q l q t ∧ am_mul Q e o q a u ∧
    am_mul Q e o k r v ∧ am_mul Q e o v b u

theorem zstep_succ (h : ZStep Q e o l j k a b) : IntrinsicSum Q j e k := by
  obtain ⟨_,_,_,_,_,jk,_⟩ := h
  exact jk

theorem zstep_total (w : rw_marked Q e o f M D P) (rl : Aligned Q e l)
    (hj : rc_count Q e o j) (ra : Aligned Q e a) (jk : IntrinsicSum Q j e k) :
    ∃ b, Aligned Q e b ∧ ZStep Q e o l j k a b := by
  obtain ⟨r,kr⟩ := (an_group w).reversible.toProbeSum.total k e
  have hk := rc_succ hj jk
  have rk := am_star_axis w (rc_self w hk)
  have rr := am_star_axis w (rc_self w (rc_succ hk kr))
  obtain ⟨t,jr,_⟩ := am_total w (am_star_axis w (rc_self w hj)) r
  obtain ⟨q,lq⟩ := (an_group w).reversible.onto l t
  obtain ⟨u,qa,_⟩ := am_total w (az_diff_axis w rl (am_closed w jr rr) lq) a
  obtain ⟨v,prod,_⟩ := am_total w rk r
  have nv := aq_live w prod (roc_live w hj jk) (roc_live w hk kr)
  have rv := am_closed w prod rr
  obtain ⟨b,bv⟩ := ap_divide w rv (am_closed w qa ra) nv
  exact ⟨b,ad_axis w bv,r,t,q,u,v,jk,kr,jr,lq,qa,prod,aq_comm w bv rv⟩

theorem zstep_single (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hj : rc_count Q e o j) (rb : Aligned Q e b)
    (first : ZStep Q e o l j k a b) (second : ZStep Q e o l j k a c) : b = c := by
  obtain ⟨_,_,_,_,_,jk,kr,jr,lq,qa,prod,vb⟩ := first
  obtain ⟨_,_,_,_,_,_,ks,js,lp,pa,prod',vc⟩ := second
  have nv := aq_live w prod (roc_live w hj jk) (roc_live w (rc_succ hj jk) kr)
  have rs := (an_group w).single kr ks
  have qp := (an_group w).cancel lq lp (am_congr w jr js am_refl rs)
  have vv := am_congr w prod prod' am_refl rs
  have bc := (am_cancel w nv vb (am_move w vc (am_rev vv) am_refl am_refl)).mpr
    (am_congr w qa pa qp am_refl)
  exact pin (rw_exact pin rb) (am_rev bc) |>.symm

#print axioms ZStep
#print axioms zstep_succ
#print axioms zstep_total
#print axioms zstep_single
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
