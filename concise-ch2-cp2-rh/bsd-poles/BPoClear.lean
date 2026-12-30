import BPoBase

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f n x y z u : X}

theorem bpo_whole (w : rw_marked Q e o f M D P) (prime : CountPrime Q e o n)
    (hx : Whole Q e o x) : BPoClear Q e o n x :=
  ⟨e,x,.inl (count_one w),bp_odd_one w prime,am_one_left,hx⟩

theorem bpo_clear_move (w : rw_marked Q e o f M D P)
    (cx : BPoClear Q e o n x) (xy : SameRow Q x y) : BPoClear Q e o n y := by
  obtain ⟨b,a,hb,ob,bx,ha⟩ := cx
  exact ⟨b,a,hb,ob,am_move w bx am_refl xy am_refl,ha⟩

/-- Multiply the two clearing rows to put both readings at the same scale. -/
theorem bpo_clear_pair (w : rw_marked Q e o f M D P) (prime : CountPrime Q e o n)
    (cx : BPoClear Q e o n x) (cy : BPoClear Q e o n y) :
    ∃ d u v, Whole Q e o d ∧ ¬ BPEven Q e o n d ∧ am_mul Q e o d x u ∧
      am_mul Q e o d y v ∧ Whole Q e o u ∧ Whole Q e o v := by
  obtain ⟨a,p,ha,oa,ax,hp⟩ := cx
  obtain ⟨b,q,hb,ob,by',hq⟩ := cy
  have ra := ad_axis w ax
  have rb := ad_axis w by'
  obtain ⟨d,ab,_⟩ := am_total w ra b
  obtain ⟨u,bp,_⟩ := am_total w rb p
  obtain ⟨v,aq,_⟩ := am_total w ra q
  exact ⟨d,u,v,whole_mul w ha hb ab,bp_odd_product w prime ha hb oa ob ab,
    am_compose w (aq_comm w ab rb) ax bp,am_compose w ab by' aq,
    whole_mul w hb hp bp,whole_mul w ha hq aq⟩

theorem bpo_add (w : rw_marked Q e o f M D P) (prime : CountPrime Q e o n)
    (cx : BPoClear Q e o n x) (cy : BPoClear Q e o n y)
    (xy : IntrinsicSum Q x y z) : BPoClear Q e o n z := by
  obtain ⟨d,p,q,hd,od,dx,dy,hp,hq⟩ := bpo_clear_pair w prime cx cy
  obtain ⟨t,dz,_⟩ := am_total w (ad_axis w dx) z
  exact ⟨d,t,hd,od,dz,whole_add w hp hq (ag_distrib w xy dx dy dz)⟩

theorem bpo_mul (w : rw_marked Q e o f M D P) (prime : CountPrime Q e o n)
    (cx : BPoClear Q e o n x) (cy : BPoClear Q e o n y)
    (xy : am_mul Q e o x y z) : BPoClear Q e o n z := by
  obtain ⟨a,p,ha,oa,ax,hp⟩ := cx
  obtain ⟨b,q,hb,ob,by',hq⟩ := cy
  obtain ⟨d,ab,_⟩ := am_total w (ad_axis w ax) b
  obtain ⟨t,pq,_⟩ := am_total w (am_star_axis w (whole_real w hp)) q
  exact ⟨d,t,whole_mul w ha hb ab,bp_odd_product w prime ha hb oa ob ab,
    aq_quad w ax by' ab xy pq,whole_mul w hp hq pq⟩

theorem bpo_sub (w : rw_marked Q e o f M D P) (prime : CountPrime Q e o n)
    (cz : BPoClear Q e o n z) (cy : BPoClear Q e o n y)
    (xy : IntrinsicSum Q x y z) : BPoClear Q e o n x := by
  obtain ⟨d,p,q,hd,od,dz,dy,hp,hq⟩ := bpo_clear_pair w prime cz cy
  obtain ⟨t,dx,_⟩ := am_total w (ad_axis w dz) x
  exact ⟨d,t,hd,od,dx,bpo_diff w hp hq (ag_distrib w xy dx dy dz)⟩

/-- If bx = a and c x² = t, then c a² = b² t. When both c and a
    avoid the prime, b must avoid it as well. -/
theorem bpo_square (w : rw_marked Q e o f M D P) (prime : CountPrime Q e o n)
    (rx : ZRational Q e o x) (xx : am_mul Q e o x x u)
    (cu : BPoClear Q e o n u) : BPoClear Q e o n x := by
  rcases bpo_parity w prime rx with ⟨b,a,hb,bx,ha,oa⟩|⟨b,a,hb,ob,bx,ha,_⟩
  · refine ⟨b,a,hb,?_,bx,ha⟩
    intro eb
    obtain ⟨c,t,hc,oc,ct,ht⟩ := cu
    obtain ⟨B,bb,_⟩ := am_total w (ad_axis w bx) b
    obtain ⟨A,aa,_⟩ := am_total w (am_star_axis w (whole_real w ha)) a
    obtain ⟨r,cA,_⟩ := am_total w (ad_axis w ct) A
    have Bt := packet_commute w ct (aq_quad w bx bx bb xx aa) cA
    exact bp_odd_product w prime hc (whole_mul w ha ha aa) oc
      (bp_odd_product w prime ha ha oa oa aa) cA (bp_even_times w (bp_even_times w eb hb bb) ht Bt)
  exact ⟨b,a,hb,ob,bx,ha⟩

#print axioms bpo_whole
#print axioms bpo_clear_move
#print axioms bpo_clear_pair
#print axioms bpo_add
#print axioms bpo_mul
#print axioms bpo_sub
#print axioms bpo_square
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
