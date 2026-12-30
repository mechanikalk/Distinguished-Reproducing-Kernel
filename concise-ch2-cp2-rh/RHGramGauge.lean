import RHProjectorGauge
import RHGramTriangle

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
variable {sign : Bool} {A B C E F G U V W Z : X × X}
variable {R : (X × X) → (X × X) → Prop}

/-- Restrict arbitrary closed-word descent to an ordered triangle,
    allowing repeated vertices and orthogonal pairs. -/
theorem gram_loop_gauge (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (ia : hs_smul Q e o i A U) (jb : hs_smul Q e o j B V) (kc : hs_smul Q e o k C W)
    (ni : ¬ SameRow Q i o) (nj : ¬ SameRow Q j o) (nk : ¬ SameRow Q k o) :
    GramLoop Q e o sign A B C r ↔ GramLoop Q e o sign U V W r := by
  let labels (D E F : X × X) (s : Bool × Bool) :=
    Bool.rec (motive := fun _ => X × X) D (Bool.rec (motive := fun _ => X × X) E F s.2) s.1
  let first := (false,false)
  let second := (true,false)
  let third := (true,true)
  let H := SnocEdge (ι:=Bool × Bool) Q e o (SnocEdge Q e o (fun T => T first second) second third) third first
  have path : EdgeWord Q e o first first H := triangle_word
  have read (D E F : X × X) :
      GramLoop Q e o sign D E F r ↔
        H (fun m n => OutgoingRatio Q e o (hs_form Q e o sign) (labels D E F m) (labels D E F n)) r := by
    constructor
    · rintro ⟨x,y,z,l,ab,bc,ca,xy,lz⟩
      exact ⟨l,z,⟨x,y,ab,bc,xy⟩,ca,lz⟩
    rintro ⟨l,z,⟨x,y,ab,bc,xy⟩,ca,lz⟩
    exact ⟨x,y,z,l,ab,bc,ca,xy,lz⟩
  have change : ∀ s, ∃ p, ¬ SameRow Q p o ∧
      hs_smul Q e o p (labels A B C s) (labels U V W s) := by
    rintro ⟨s,t⟩
    cases s
    · exact ⟨i,ni,ia⟩
    cases t
    · exact ⟨j,nj,jb⟩
    exact ⟨k,nk,kc⟩
  exact (read A B C).trans ((outgoing_gauge (sign:=sign) (x:=r) w pin path change).trans
    (read U V W).symm)

theorem gram_loop_domain (w : rw_marked Q e o f M D P)
    (h : GramLoop Q e o sign A B C r) :
    Aligned Q e A.1 ∧ Aligned Q e B.1 ∧ Aligned Q e C.1 ∧
      ¬ hs_form Q e o sign A A o ∧ ¬ hs_form Q e o sign B B o ∧ ¬ hs_form Q e o sign C C o := by
  obtain ⟨_,_,_,_,⟨_,_,aa,_,na,_⟩,⟨_,_,bb,_,nb,_⟩,⟨_,_,cc,_,nc,_⟩,_⟩ := h
  exact ⟨(hs_args w aa).1,(hs_args w bb).1,(hs_args w cc).1,
    fun z => na (hs_unique w aa z),fun z => nb (hs_unique w bb z),fun z => nc (hs_unique w cc z)⟩

/-- Three independent lifts preserve all four cyclic readings. The
    normalized determinant follows from the signed Gram comparison. -/
theorem gram_triangle_rescale (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (ia : hs_smul Q e o i A U) (jb : hs_smul Q e o j B V) (kc : hs_smul Q e o k C W)
    (ni : ¬ SameRow Q i o) (nj : ¬ SameRow Q j o) (nk : ¬ SameRow Q k o)
    (first : GramTriangle Q e o sign A B C a b c r d) :
    GramTriangle Q e o sign U V W a b c r d := by
  obtain ⟨ra,rb,rc,_⟩ := gram_loop_domain w first.2.2.2.1
  have uv := (gram_scale w ra rb rb ra ni nj nj ni ia jb jb ia).mp first.1
  have vw := (gram_scale w rb rc rc rb nj nk nk nj jb kc kc jb).mp first.2.1
  have wu := (gram_scale w rc ra ra rc nk ni ni nk kc ia ia kc).mp first.2.2.1
  have loop := (gram_loop_gauge w pin ia jb kc ni nj nk).mp first.2.2.2.1
  obtain ⟨ru,rv,rw',nu,nv,nw⟩ := gram_loop_domain w loop
  obtain ⟨t,vol⟩ := gram_normalized_total w sign ru rv rw' nu nv nw
  have second : GramTriangle Q e o sign U V W a b c r t := ⟨uv,vw,wu,loop,vol⟩
  obtain ⟨_,_,_,_,_,star,_,_,sum,_⟩ := gram_triangle_identity w first
  have td := (gram_triangle_compare w second first am_refl am_refl am_refl
    star star sum sum).mpr am_refl
  obtain ⟨x,u,y,z,v,h,ab,ac,ba,bc,ca,cb,hf,hg,hh,T,fg,ht⟩ := vol
  exact ⟨uv,vw,wu,loop,x,u,y,z,v,h,ab,ac,ba,bc,ca,cb,hf,hg,hh,T,fg,hp_dot_move w ht td⟩

theorem gram_triangle_gauge (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (ia : hs_smul Q e o i A U) (jb : hs_smul Q e o j B V) (kc : hs_smul Q e o k C W)
    (ni : ¬ SameRow Q i o) (nj : ¬ SameRow Q j o) (nk : ¬ SameRow Q k o) :
    GramTriangle Q e o sign A B C a b c r d ↔ GramTriangle Q e o sign U V W a b c r d := by
  obtain ⟨_,au,na⟩ := projector_unscale w ia ni
  obtain ⟨_,bv,nb⟩ := projector_unscale w jb nj
  obtain ⟨_,cw,nc⟩ := projector_unscale w kc nk
  exact ⟨gram_triangle_rescale w pin ia jb kc ni nj nk,gram_triangle_rescale w pin au bv cw na nb nc⟩

theorem gram_normalized_packet (w : rw_marked Q e o f M D P) :
    GramNormalized Q e o sign A B C d ↔ ∃ a b c r, GramTriangle Q e o sign A B C a b c r d := by
  constructor
  · intro vol
    have saved := vol
    obtain ⟨x,u,y,z,v,t,ab,ac,ba,bc,ca,cb,_⟩ := saved
    obtain ⟨a,xy,_⟩ := am_total w (gram_entry_axis w ab) y
    obtain ⟨b,zt,_⟩ := am_total w (gram_entry_axis w bc) t
    obtain ⟨c,vu,_⟩ := am_total w (gram_entry_axis w ca) u
    obtain ⟨i,xz,_⟩ := am_total w (gram_entry_axis w ab) z
    obtain ⟨r,iv,_⟩ := am_total w (am_closed w xz (gram_entry_axis w bc)) v
    exact ⟨a,b,c,r,gram_ratio_pair w ab ba xy,gram_ratio_pair w bc cb zt,
      gram_ratio_pair w ca ac vu,⟨x,z,v,i,ab,bc,ca,xz,iv⟩,vol⟩
  rintro ⟨_,_,_,_,h⟩
  exact h.2.2.2.2

theorem gram_normalized_gauge (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (ia : hs_smul Q e o i A U) (jb : hs_smul Q e o j B V) (kc : hs_smul Q e o k C W)
    (ni : ¬ SameRow Q i o) (nj : ¬ SameRow Q j o) (nk : ¬ SameRow Q k o) :
    GramNormalized Q e o sign A B C d ↔ GramNormalized Q e o sign U V W d := by
  constructor
  · intro h
    obtain ⟨_,_,_,_,p⟩ := (gram_normalized_packet w).mp h
    exact ((gram_triangle_gauge w pin ia jb kc ni nj nk).mp p).2.2.2.2
  intro h
  obtain ⟨_,_,_,_,p⟩ := (gram_normalized_packet w).mp h
  exact ((gram_triangle_gauge w pin ia jb kc ni nj nk).mpr p).2.2.2.2

#print axioms gram_loop_gauge
#print axioms gram_loop_domain
#print axioms gram_triangle_rescale
#print axioms gram_triangle_gauge
#print axioms gram_normalized_packet
#print axioms gram_normalized_gauge
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
