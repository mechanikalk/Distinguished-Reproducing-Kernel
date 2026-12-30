import RHKernelCycle
import RHNorm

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
variable {sign : Bool}
variable {ι : Type} {α β γ δ : ι}
variable {U V Z : ι → ι → X → Prop} {F : (ι → ι → X → Prop) → X → Prop}
variable {A B : ι → X × X} {R : (X × X) → (X × X) → Prop}

theorem amplitude_reverse (w : rw_marked Q e o f M D P)
    (h : Amplitude Q e o (fun i j => hs_form Q e o sign (A i) (A j)) α β x) :
    ∃ y, Amplitude Q e o (fun i j => hs_form Q e o sign (A i) (A j)) β α y ∧
      am_star Q e o x y := by
  obtain ⟨p,q,t,a,hp,hq,pq,ha,xt⟩ := h
  obtain ⟨y,ry,xy,_⟩ := am_star_total w (ad_axis w xt)
  obtain ⟨b,yt,_⟩ := am_total w ry t
  have tt : am_star Q e o t t := by
    obtain ⟨_,_,pp,_⟩ := hp
    obtain ⟨_,_,qq,_⟩ := hq
    exact ac_star_product w (ro_self w pp.1) (ro_self w qq.1) pq pq
  exact ⟨y,⟨q,p,t,b,hq,hp,aq_comm w pq (diagonal_live w hq).1,
    hs_swap w ha (ac_star_product w xy tt xt yt),yt⟩,xy⟩

theorem amplitude_pair (w : rw_marked Q e o f M D P)
    (h : Amplitude Q e o (fun i j => hs_form Q e o sign (A i) (A j)) α β x)
    (g : Amplitude Q e o (fun i j => hs_form Q e o sign (A i) (A j)) β α y) :
    Aligned Q e x ∧ Aligned Q e y ∧ ∃ r, am_mul Q e o x y r ∧
      GramCross Q e o sign (A α) (A β) (A β) (A α) r := by
  obtain ⟨p,q,t,a,hp,hq,pq,ha,xt⟩ := h
  have rq := (diagonal_live w hq).1
  obtain ⟨b,yt,hb⟩ := amplitude_product
    (U:=fun i j => hs_form Q e o sign (A i) (A j)) (α:=β) (β:=α) w (fun _ _ _ _ => hs_unique w) g hq hp (aq_comm w pq rq)
  obtain ⟨i,hi,pi,pp⟩ := hp
  obtain ⟨j,hj,pj,qq⟩ := hq
  obtain ⟨d,ij,_⟩ := am_total w (hs_axis w hi) j
  obtain ⟨r,xy,_⟩ := am_total w (ad_axis w xt) y
  obtain ⟨s,rd,_⟩ := am_total w (am_closed w xy (ad_axis w yt)) d
  have nd := aq_live w ij (aq_live w pp pi.2 pi.2) (aq_live w qq pj.2 pj.2)
  exact ⟨ad_axis w xt,ad_axis w yt,r,xy,a,b,i,j,ha,hb,hi,hj,s,d,
    aq_quad w xy (aq_quad w pp qq pq pq ij) xt yt rd,ij,nd,rd⟩

theorem cycle_norm (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (path : EdgeWord Q e o α α F)
    (diag : ∀ i, ∃ d, hs_form Q e o sign (A i) (A i) d ∧ ro_positive Q e o d)
    (h : CycleProduct Q e o sign A F x) :
    ∃ n, NormAt Q e o x n ∧ F (fun i j => GramCross Q e o sign (A i) (A j) (A j) (A i)) n := by
  let E := Amplitude Q e o (fun i j => hs_form Q e o sign (A i) (A j))
  have hx : F E x := (cycle_amplitude w pin path diag h x).mpr rfl
  obtain ⟨y,hy,xy⟩ := word_adjoint (U:=E) (V:=fun i j => E j i) w path
    (fun i j _ => amplitude_reverse (A:=A) (α:=i) (β:=j) w) hx
  obtain ⟨_,_,n,prod,hn⟩ := word_zip (U:=E) (V:=fun i j => E j i)
    (Z:=fun i j => GramCross Q e o sign (A i) (A j) (A j) (A i)) w path
    (fun i j _ _ => amplitude_pair (A:=A) (α:=i) (β:=j) w) hx hy
  exact ⟨n,⟨y,xy,prod⟩,hn⟩

/-- A triple can be evaluated inside its own positive domain without
    any positivity condition on the rest of the homogeneous plane. -/
theorem triangle_norm (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    {a b c : X × X}
    (pa : ∃ d, hs_form Q e o sign a a d ∧ ro_positive Q e o d)
    (pb : ∃ d, hs_form Q e o sign b b d ∧ ro_positive Q e o d)
    (pc : ∃ d, hs_form Q e o sign c c d ∧ ro_positive Q e o d)
    (h : CycleTriangle Q e o sign a b c t) :
    ∃ i j k l n, GramCross Q e o sign a b b a i ∧ GramCross Q e o sign b c c b j ∧
      GramCross Q e o sign c a a c k ∧ am_mul Q e o i j l ∧ am_mul Q e o l k n ∧ NormAt Q e o t n := by
  let G := fun p : X × X => ∃ d, hs_form Q e o sign p p d ∧ ro_positive Q e o d
  let A' := fun p : Subtype G => p.val
  have path := triangle_word (Q:=Q) (e:=e) (o:=o) (α:=show Subtype G from ⟨a,pa⟩) (β:=⟨b,pb⟩) (γ:=⟨c,pc⟩)
  obtain ⟨n,tn,l,k,⟨i,j,ab,bc,ij⟩,ca,lk⟩ := cycle_norm w pin path (A:=A')
    (sign:=sign) (fun p => p.property) (triangle_cycle.mpr h)
  exact ⟨i,j,k,l,n,ab,bc,ca,ij,lk,tn⟩

#print axioms amplitude_reverse
#print axioms amplitude_pair
#print axioms cycle_norm
#print axioms triangle_norm
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
