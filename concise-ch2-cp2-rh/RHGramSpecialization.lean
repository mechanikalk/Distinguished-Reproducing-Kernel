import RHGramRoot
import RHGramConstant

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
variable {A B C U V W : X × X}

/-- Any three independent nonzero rescalings preserve the entire
    characteristic polynomial on the recovered scalar axis. -/
theorem gram_cubic_gauge (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (tri : GramTriangle Q e o sign A B C a b c r d)
    (ia : hs_smul Q e o i A U) (jb : hs_smul Q e o j B V) (kc : hs_smul Q e o k C W)
    (ni : ¬ SameRow Q i o) (nj : ¬ SameRow Q j o) (nk : ¬ SameRow Q k o)
    (rh : Aligned Q e h) :
    GramCharacteristic Q e o sign A B C h l ↔ GramCharacteristic Q e o sign U V W h l := by
  have other := (gram_triangle_gauge w pin ia jb kc ni nj nk).mp tri
  obtain ⟨_,_,_,_,_,rs,_⟩ := gram_triangle_identity w tri
  exact (gram_characteristic w tri rs rh).trans (gram_characteristic w other rs rh).symm

/-- Replace the outgoing ratios by the entries divided by both positive
    diagonal roots. One Hermitian matrix reads all pairs, the cycle, the
    determinant and the full characteristic polynomial. -/
theorem gram_specialization (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (tri : GramTriangle Q e o sign A B C a b c r d)
    (pa : ∃ d, hs_form Q e o sign A A d ∧ ro_positive Q e o d)
    (pb : ∃ d, hs_form Q e o sign B B d ∧ ro_positive Q e o d)
    (pc : ∃ d, hs_form Q e o sign C C d ∧ ro_positive Q e o d) :
    ∃ x u y z v t i s,
      Amplitude Q e o (hs_form Q e o sign) A B x ∧
      Amplitude Q e o (hs_form Q e o sign) A C u ∧
      Amplitude Q e o (hs_form Q e o sign) B A y ∧
      Amplitude Q e o (hs_form Q e o sign) B C z ∧
      Amplitude Q e o (hs_form Q e o sign) C A v ∧
      Amplitude Q e o (hs_form Q e o sign) C B t ∧
      am_star Q e o x y ∧ am_star Q e o z t ∧ am_star Q e o v u ∧
      am_mul Q e o x y a ∧ am_mul Q e o z t b ∧ am_mul Q e o v u c ∧
      am_mul Q e o x z i ∧ am_mul Q e o i v r ∧ am_star Q e o r s ∧
      hp_det Q e o (e,x,u) (y,e,z) (v,t,e) d ∧
      ∀ h k, Aligned Q e h → (CenteredDet Q e o x u y z v t h k ↔ RankCubic Q e o a b c r s h k) := by
  obtain ⟨i,j,k,U,V,W,ia,jb,kc,ni,nj,nk,uu,vv,ww,f₁,f₂,f₃,f₄,f₅,f₆⟩ := gram_unit_matrix w pin pa pb pc
  have other := (gram_triangle_gauge w pin ia jb kc ni nj nk).mpr tri
  obtain ⟨x,u,y,z,v,t,ab,ac,ba,bc,ca,cb,det⟩ := other.2.2.2.2
  have adj {E F : X × X} {p q : X}
      (ee : hs_form Q e o sign E E e) (ff : hs_form Q e o sign F F e)
      (ef : OutgoingRatio Q e o (hs_form Q e o sign) E F p)
      (fe : OutgoingRatio Q e o (hs_form Q e o sign) F E q) : am_star Q e o p q := by
    obtain ⟨_,_,st,ep,eq⟩ := gram_ratio_adjoint w ee ff ef fe
    have pq := (am_cancel w (am_one_live w) ep eq).mpr am_refl
    exact am_star_rev w (am_star_move w st am_refl (am_rev pq))
  obtain ⟨l,xz,_⟩ := am_total w (gram_entry_axis w ab) z
  obtain ⟨r',lv,_⟩ := am_total w (am_closed w xz (gram_entry_axis w bc)) v
  have eq := gram_loop_single w (x:=r') ⟨x,z,v,l,ab,bc,ca,xz,lv⟩ other.2.2.2.1
  obtain ⟨s,_,_,_,_,rs,_⟩ := gram_triangle_identity w tri
  refine ⟨x,u,y,z,v,t,l,s,(f₁ x).mp ab,(f₂ u).mp ac,(f₃ y).mp ba,(f₄ z).mp bc,(f₅ v).mp ca,(f₆ t).mp cb,
    adj uu vv ab ba,adj vv ww bc cb,adj ww uu ca ac,
    gram_pair_product w ab ba other.1,gram_pair_product w bc cb other.2.1,
    gram_pair_product w ca ac other.2.2.1,xz,am_move w lv am_refl am_refl eq,rs,det,?_⟩
  intro h k rh
  exact (gram_characteristic_at w pin ab ac ba bc ca cb).symm.trans (gram_characteristic w other rs rh)

#print axioms gram_cubic_gauge
#print axioms gram_specialization
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
