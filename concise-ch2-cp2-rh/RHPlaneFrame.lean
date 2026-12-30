import RHBoundLaws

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
variable {R S T : X → X → Prop} {A B C E F G H I J N U V W Y Z : X}

/-- A pair of perpendicular directions of the same nonzero squared length.
    No spanning condition is imposed. -/
def PlaneFrame (Q : X → X → Prop) (e o n u v : X) :=
  ¬ SameRow Q n o ∧ ap_value Q e o u u n ∧ ap_value Q e o v v n ∧ ap_value Q e o u v o

/-- The determinant functional supplies an orthogonal companion at any radius. -/
theorem frame_complete (w : rw_marked Q e o f M D P)
    (xx : ap_value Q e o x x n) (live : ¬ SameRow Q n o) :
    ∃ y, PlaneFrame Q e o n x y ∧ wa Q e f o y x n ∧
      ∀ {u t}, wa Q e f o u x t → ap_value Q e o u y t := by
  obtain ⟨y,dir⟩ := hs_section_direction w x
  obtain ⟨a,yx,h⟩ := hs_section_dual w dir x
  have det := wa_compat w yx am_refl am_refl (ap_unique w h xx)
  exact ⟨y,⟨live,xx,dir det,dir (wa_self w x)⟩,det,dir⟩

/-- Lift only the proof of separation to three homogeneous coordinates. -/
theorem frame_separates (w : rw_marked Q e o f M D P) (basis : PlaneFrame Q e o n u v)
    (xu : ap_value Q e o x u a) (yu : ap_value Q e o y u a)
    (xv : ap_value Q e o x v b) (yv : ap_value Q e o y v b) : SameRow Q x y := by
  obtain ⟨live,uu,vv,uv⟩ := basis
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have lift {i j c : X} (h : ap_value Q e o i j c) :
      hs_form Q e o true (o,i) (o,j) c :=
    ⟨o,o,c,c,am_star_zero,am_zero_left,h,am_refl,(zero c).1⟩
  have first (i : X) : hs_form Q e o true (e,o) (o,i) o :=
    ⟨o,o,o,o,am_star_zero,am_one_left,ap_zero w i,am_refl,(zero o).1⟩
  have base : hs_frame Q e o true (e,o) (o,u) (o,v) :=
    ⟨(hs_basis_frame w true).1,fun h => live (hs_unique w (lift uu) h),
      fun h => live (hs_unique w (lift vv) h),first u,first v,lift uv⟩
  exact (hs_frame_compare w base (U:=(o,x)) (V:=(o,y))
    (hs_swap w (first x) am_star_zero) (hs_swap w (first y) am_star_zero)
    (lift xu) (lift yu) (lift xv) (lift yv)).2

def FrameSum (Q : X → X → Prop) (e o u v a b x : X) :=
  ∃ p q, am_mul Q e o a u p ∧ am_mul Q e o b v q ∧ IntrinsicSum Q p q x

theorem frame_sum_total (w : rw_marked Q e o f M D P)
    (ra : Aligned Q e a) (rb : Aligned Q e b) (u v : X) :
    ∃ x, FrameSum Q e o u v a b x := by
  obtain ⟨p,au,_⟩ := am_total w ra u
  obtain ⟨q,bv,_⟩ := am_total w rb v
  obtain ⟨x,pq⟩ := (an_group w).reversible.toProbeSum.total p q
  exact ⟨x,p,q,au,bv,pq⟩

theorem frame_sum_read (w : rw_marked Q e o f M D P) (basis : PlaneFrame Q e o n u v)
    (z : FrameSum Q e o u v a b x) (ai : am_mul Q e o a n i) (bj : am_mul Q e o b n j) :
    ap_value Q e o x u i ∧ ap_value Q e o x v j := by
  obtain ⟨_,uu,vv,uv⟩ := basis
  obtain ⟨p,q,au,bv,pq⟩ := z
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  exact ⟨ap_add w (ap_linear w uu au ai)
      (ap_linear w (ap_swap w uv am_star_zero) bv (am_zero_right w (ad_axis w bv))) pq (zero i).2,
    ap_add w (ap_linear w uv au (am_zero_right w (ad_axis w au)))
      (ap_linear w vv bv bj) pq (zero j).1⟩

theorem frame_expansion (w : rw_marked Q e o f M D P) (basis : PlaneFrame Q e o n u v) (x : X) :
    ∃ a b, FrameSum Q e o u v a b x := by
  obtain ⟨i,xu,_⟩ := ap_total w x u
  obtain ⟨j,xv,_⟩ := ap_total w x v
  obtain ⟨a,ai⟩ := ap_divide w basis.2.1.1 xu.1 basis.1
  obtain ⟨b,bj⟩ := ap_divide w basis.2.1.1 xv.1 basis.1
  obtain ⟨y,h⟩ := frame_sum_total w (ad_axis w ai) (ad_axis w bj) u v
  obtain ⟨yu,yv⟩ := frame_sum_read w basis h ai bj
  obtain ⟨p,q,au,bv,pq⟩ := h
  exact ⟨a,b,p,q,au,bv,(ag_rows w am_refl am_refl (frame_separates w basis yu xu yv xv)).mp pq⟩

#print axioms PlaneFrame
#print axioms frame_complete
#print axioms frame_separates
#print axioms FrameSum
#print axioms frame_sum_total
#print axioms frame_sum_read
#print axioms frame_expansion
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
