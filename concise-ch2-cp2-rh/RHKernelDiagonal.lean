import RHWordCube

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

theorem compact_positive (w : rw_marked Q e o f M D P)
    (h : hs_pair Q e o true e x e x a) : ro_positive Q e o a := by
  obtain ⟨_,_,xx,st,sum⟩ := (hs_affine w).mp h
  exact ro_rise w (ro_diag w xx) (ro_unit w)
    (an_swap w ((ag_rows w am_refl (am_rev st) am_refl).mp sum))

theorem compact_entries (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z) :
    (∀ x y z, K x y z → Aligned Q e z) ∧
    (∀ x y a b, K x y a → K x y b → SameRow Q a b) ∧
    ∀ x, ∃ d, K x x d ∧ ro_positive Q e o d := by
  refine ⟨?_,?_,?_⟩
  · intro x y z h
    obtain ⟨_,_,cube⟩ := (hs_compact w).mp ((k' x y z).mp h)
    exact (cube_input w cube).2
  · intro x y a b ha hb
    obtain ⟨_,_,uniq⟩ := (ac_total w x y).1
    exact am_trans (uniq a ((k' x y a).mp ha)) (am_rev (uniq b ((k' x y b).mp hb)))
  intro x
  obtain ⟨_,xx⟩ := hs_total w true am_unit am_unit x x
  obtain ⟨d,cube,_⟩ := denominator_cube w (hs_axis w xx)
  exact ⟨d,(k' _ _ _).mpr ((hs_compact w).mpr ⟨_,xx,cube⟩),cube_positive w cube (compact_positive w xx)⟩

theorem partner_entries (w : rw_marked Q e o f M D P)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    (∀ x y z, L x y z → Aligned Q e z) ∧
    (∀ x y a b, L x y a → L x y b → SameRow Q a b) ∧
    ∀ x, rball Q e o x → ∃ d, L x x d ∧ ro_positive Q e o d := by
  refine ⟨?_,?_,?_⟩
  · intro x y z h
    obtain ⟨_,_,_,_,inv⟩ := (hs_partner w).mp ((l' x y z).mp h)
    rcases inv with ⟨_,z⟩|nz
    · exact am_along (am_null w) (am_rev z)
    exact ad_axis w (am_reverse w nz)
  · intro x y a b ha hb
    obtain ⟨_,_,uniq⟩ := (ac_total w x y).2
    exact am_trans (uniq a ((l' x y a).mp ha)) (am_rev (uniq b ((l' x y b).mp hb)))
  intro x hx
  obtain ⟨_,xx⟩ := hs_total w false am_unit am_unit x x
  obtain ⟨d,cube,rd⟩ := denominator_cube w (hs_axis w xx)
  have pd := cube_positive w cube ((hs_ball w xx).mp hx)
  obtain ⟨a,_,na,_,da,ad,_⟩ := am_inverse w rd pd.2
  exact ⟨a,(l' _ _ _).mpr ((hs_partner w).mpr ⟨_,d,xx,cube,.inr da⟩),
    ro_quot w pd.1 (ro_unit w).1 pd.2 ad,na⟩

theorem inverse_ratio (w : rw_marked Q e o f M D P)
    (cd : am_mul Q e o c d n) (ny : am_mul Q e o n y e)
    (dz : am_mul Q e o d z e) :
    am_mul Q e o x z y ↔ am_mul Q e o c x e := by
  have nn : ¬ SameRow Q n o := fun h => am_one_live w ((am_zero w ny).mpr (.inl h))
  constructor
  · intro xz
    obtain ⟨_,cx,_⟩ := am_total w (ad_axis w cd) x
    have prod := aq_quad w cd xz cx dz ny
    have eq := am_congr w prod (am_one_right w (ad_axis w prod)) am_refl am_refl
    exact am_move w cx am_refl am_refl (am_rev eq)
  intro cx
  obtain ⟨_,xz,_⟩ := am_total w (ad_axis w (am_reverse w cx)) z
  have prod := aq_quad w cx dz cd xz am_one_left
  exact am_move w xz am_refl am_refl ((am_cancel w nn prod ny).mpr am_refl)

#print axioms compact_positive
#print axioms compact_entries
#print axioms partner_entries
#print axioms inverse_ratio
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
