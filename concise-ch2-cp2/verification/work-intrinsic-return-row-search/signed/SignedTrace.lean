import SignedConverse

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {R S T : X → X → Prop}
variable {B : X → Prop} {U V : X → X → X → Prop}

/-- The unhalved self-adjoint component. -/
def hs_trace (Q : X → X → Prop) (e o a t : X) :=
  ∃ b, am_star Q e o a b ∧ IntrinsicSum Q a b t

theorem hs_trace_total (w : rw_marked Q e o f M D P) (ra : Aligned Q e a) :
    ∃ t, hs_trace Q e o a t := by
  obtain ⟨b,_,ab,_⟩ := am_star_total w ra
  obtain ⟨t,s⟩ := (an_group w).reversible.toProbeSum.total a b
  exact ⟨t,b,ab,s⟩

theorem hs_trace_axis (w : rw_marked Q e o f M D P) (h : hs_trace Q e o a t) :
    Aligned Q e a ∧ am_star Q e o t t := by
  obtain ⟨b,ab,s⟩ := h
  exact ⟨am_star_axis w ab,ap_star_add w ab (am_star_rev w ab) s (an_swap w s)⟩

theorem hs_trace_move (w : rw_marked Q e o f M D P) (h : hs_trace Q e o a t)
    (ab : SameRow Q a b) (tu : SameRow Q t u) : hs_trace Q e o b u := by
  obtain ⟨c,ac,s⟩ := h
  exact ⟨c,am_star_move w ac ab am_refl,(ag_rows w ab am_refl tu).mp s⟩

theorem hs_trace_unique (w : rw_marked Q e o f M D P) (h : hs_trace Q e o a t)
    (k : hs_trace Q e o b u) (ab : SameRow Q a b) : SameRow Q t u := by
  obtain ⟨c,ac,s⟩ := h
  obtain ⟨d,bd,r⟩ := k
  exact (an_group w).single ((ag_rows w ab (am_star_congr w ac bd ab) am_refl).mp s) r

/-- Equal traces, before and after multiplication by the same
    non-self-adjoint scalar, force the two rows to coincide. -/
theorem hs_trace_separates (w : rw_marked Q e o f M D P)
    (ij : am_star Q e o i j) (ne : ¬ SameRow Q i j)
    (a₀ : hs_trace Q e o a t) (b₀ : hs_trace Q e o b t)
    (ia : am_mul Q e o i a x) (ib : am_mul Q e o i b y)
    (a₁ : hs_trace Q e o x u) (b₁ : hs_trace Q e o y u) : SameRow Q a b := by
  obtain ⟨p,ap,pa⟩ := a₀
  obtain ⟨q,bq,qb⟩ := b₀
  obtain ⟨r,xr,rx⟩ := a₁
  obtain ⟨s,ys,sy⟩ := b₁
  obtain ⟨d,bd⟩ := (an_group w).reversible.onto b a
  have rd := az_diff_axis w (am_star_axis w bq) (am_star_axis w ap) bd
  have pd := az_difference w pa qb bd
  obtain ⟨k,ik,_⟩ := am_total w (am_star_axis w ij) d
  have rk := az_difference w rx sy (ag_distrib w bd ib ik ia)
  obtain ⟨v,jp,_⟩ := am_total w (am_star_axis w (am_star_rev w ij)) p
  obtain ⟨z,jq,_⟩ := am_total w (am_star_axis w (am_star_rev w ij)) q
  obtain ⟨l,jd,_⟩ := am_total w (am_star_axis w (am_star_rev w ij)) d
  have rv := am_star_congr w xr (ac_star_product w ij ap ia jp) am_refl
  have sz := am_star_congr w ys (ac_star_product w ij bq ib jq) am_refl
  have kl := (an_group w).cancel ((ag_rows w rv am_refl sz).mp rk)
    (ag_distrib w pd jp jd jq) am_refl
  rcases hs_row_cases w d o with zero|live
  · exact (an_group w).single ((ag_rows w am_refl zero am_refl).mp bd)
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) b).2
  exact (ne ((am_cancel w live (aq_comm w ik rd) (aq_comm w jd rd)).mpr kl)).elim

/-- Write T = q + q* and N = q q*. If a is multiplied by q twice,
    its successive traces u,v,k satisfy N u + k = T v. -/
theorem hs_trace_step (w : rw_marked Q e o f M D P)
    (qp : am_star Q e o q p) (qt : IntrinsicSum Q q p t) (qn : am_mul Q e o q p n)
    (qa : am_mul Q e o q a r) (qr : am_mul Q e o q r s)
    (au : hs_trace Q e o a u) (rv : hs_trace Q e o r v) (sk : hs_trace Q e o s k)
    (nu : am_mul Q e o n u x) (tv : am_mul Q e o t v y) : IntrinsicSum Q x k y := by
  obtain ⟨b,ab,ba⟩ := au
  obtain ⟨c,rc,cr⟩ := rv
  obtain ⟨d,sd,ds⟩ := sk
  have rp := am_star_axis w (am_star_rev w qp)
  have rt := ad_axis w tv
  obtain ⟨g,pb,_⟩ := am_total w rp b
  obtain ⟨h,pc,_⟩ := am_total w rp c
  have bc := am_move w pb am_refl am_refl
    (am_star_congr w (ac_star_product w qp ab qa pb) rc am_refl)
  have cd := am_move w pc am_refl am_refl
    (am_star_congr w (ac_star_product w qp rc qr pc) sd am_refl)
  obtain ⟨l,pr,_⟩ := am_total w rp r
  obtain ⟨m,qc,_⟩ := am_total w (ad_axis w qa) c
  have lm := ag_distrib w ba (am_compose w (aq_comm w qn rp) qa pr)
    (am_compose w qn bc qc) nu
  obtain ⟨i,tr,_⟩ := am_total w rt r
  obtain ⟨j,tc,_⟩ := am_total w rt c
  exact raq_medial w (ad_right w (an_group w) (an_swap w qt) pr qr tr)
    (ad_right w (an_group w) qt qc cd tc) lm ds (ag_distrib w cr tr tc tv)

#print axioms hs_trace
#print axioms hs_trace_total
#print axioms hs_trace_axis
#print axioms hs_trace_move
#print axioms hs_trace_unique
#print axioms hs_trace_separates
#print axioms hs_trace_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
