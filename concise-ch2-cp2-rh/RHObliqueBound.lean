import RHObliqueSkew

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

/-- On the compact carrier the squared output norm is bounded above
    by the squared input norm. No reference to an adjoint appears here. -/
def Contractive (Q : X → X → Prop) (e o : X) (R : (X × X) → (X × X) → Prop) :=
  ∀ U V a b, R U V → hs_form Q e o true U U a → hs_form Q e o true V V b →
    ∃ g, IntrinsicSum Q b g a ∧ ro_real_square Q e o g

/-- If h(U,V)=h(V,V), then the difference of the diagonals is the
    square of the residual. Equality detects both component rows. -/
theorem compact_residual (w : rw_marked Q e o f M D P)
    (uu : hs_form Q e o true U U a) (vv : hs_form Q e o true V V b)
    (uv : hs_form Q e o true U V b) :
    ∃ g, IntrinsicSum Q b g a ∧ ro_real_square Q e o g ∧
      (SameRow Q g o → SameRow Q U.1 V.1 ∧ SameRow Q U.2 V.2) := by
  have group := an_group w
  have zero := group.reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨x,vx⟩ := group.reversible.onto V.1 U.1
  obtain ⟨y,vy⟩ := group.reversible.onto V.2 U.2
  have xv := hs_minus_left w uv vv vx vy (zero b).2
  have rx := (hs_args w xv).1
  obtain ⟨g,gg⟩ := hs_total w true rx rx y y
  have ux := hs_add w (hs_swap w xv am_star_zero) gg vx vy (zero g).1
  have xu := hs_swap w ux (hs_adjoint w gg gg)
  obtain ⟨c,bg⟩ := group.reversible.toProbeSum.total b g
  have eq := hs_unique w (hs_add w (hs_swap w uv (hs_adjoint w vv vv)) xu vx vy bg) uu
  refine ⟨g,(ag_rows w am_refl am_refl eq).mp bg,compact_square w gg,?_⟩
  intro z
  obtain ⟨xo,yo⟩ := (hs_anisotropic w).mp ((hs_zero w gg).mp z)
  exact ⟨am_rev ((rc_add_zero w xo).mp vx),am_rev ((rc_add_zero w yo).mp vy)⟩

theorem oblique_contractive (w : rw_marked Q e o f M D P)
    (adj : FormAdjoint Q e o true (Oblique Q e o true A B) (Oblique Q e o true A B)) :
    Contractive Q e o (Oblique Q e o true A B) := by
  intro U V a b act uu vv
  have fixed : Oblique Q e o true A B V V := by
    obtain ⟨_,ub,vb⟩ := oblique_preserves w act
    obtain ⟨_,_,_,ab,_⟩ := id act
    exact (oblique_at w ab vb).mpr ((oblique_at w ab ub).mp act)
  obtain ⟨g,bg,sq,_⟩ := compact_residual w uu vv ((adj U V V V b act fixed).mp vv)
  exact ⟨g,bg,sq⟩

/-- Testing the single input B suffices. Its comparison with B is
    preserved, so its norm can only increase. -/
theorem oblique_one_test (w : rw_marked Q e o f M D P)
    (act : Oblique Q e o true A B B V) (bb : hs_form Q e o true B B b)
    (vv : hs_form Q e o true V V a) (bound : ∃ g, IntrinsicSum Q a g b ∧ ro_real_square Q e o g) :
    SamePolar Q e o true A.1 A.2 B.1 B.2 := by
  obtain ⟨d,_,_,ab,nd,_⟩ := id act
  obtain ⟨_,i,id',iv⟩ := (oblique_at w ab bb).mp act
  obtain ⟨g,bg,sg,get⟩ := compact_residual w vv bb (hs_first w ab iv.1 iv.2 id')
  obtain ⟨l,al,sl⟩ := bound
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨r,gl⟩ := (an_group w).reversible.toProbeSum.total g l
  have ro := (an_group w).cancel (az_rotate w bg gl al) (zero b).2 am_refl
  have z := (ro_proper w sg sl ((ag_rows w am_refl am_refl ro).mp gl)).1
  obtain ⟨first,second⟩ := get z
  have ib : hs_smul Q e o i A B :=
    ⟨am_move w iv.1 am_refl am_refl first,am_move w iv.2 am_refl am_refl second⟩
  have ni : ¬ SameRow Q i o := by
    intro iz
    have bo₁ := (am_zero w ib.1).mpr (.inl iz)
    have bo₂ := (am_zero w ib.2).mpr (.inl iz)
    obtain ⟨_,ba⟩ := hs_total w true (hs_args w ab).2 (hs_args w ab).1 B.2 A.2
    have bz : hs_form Q e o true B A o := hs_first w ba
      (am_move w am_zero_left am_refl am_refl (am_rev bo₁))
      (am_move w am_zero_left am_refl am_refl (am_rev bo₂)) am_zero_left
    exact nd (hs_unique w ab (hs_swap w bz am_star_zero))
  exact (polar_row_iff w (hs_args w ab).1 (hs_args w ab).2).mpr ⟨i,ni,ib⟩

#print axioms Contractive
#print axioms compact_residual
#print axioms oblique_contractive
#print axioms oblique_one_test
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
