import RHDeletionNorm
import RHTranspose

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

/-- Clearing one deletion gives (u−1)a = ub. -/
theorem removed_multiple (w : rw_marked Q e o f M D P)
    (ej : IntrinsicSum Q e j u) (bd : IntrinsicSum Q b d a)
    (ud : am_mul Q e o u d a) (ja : am_mul Q e o j a t) : am_mul Q e o u b t := by
  have group := an_group w
  obtain ⟨l,ub,_⟩ := am_total w (ad_axis w ud) b
  obtain ⟨_,ua,_⟩ := am_total w (ad_axis w ud) a
  have lt := group.cancel (an_swap w (ag_distrib w bd ub ud ua))
    (ad_right w group ej am_one_left ja ua) am_refl
  exact am_move w ub am_refl am_refl lt

/-- The paired leading coefficients x=ac and y=bh determine
    the shift through n y + z x = 0. No division by either deleted
    coefficient is used, and no phase condition is assumed. -/
theorem paired_coefficient (w : rw_marked Q e o f M D P)
    (bd : IntrinsicSum Q b d a) (hg : IntrinsicSum Q h g c)
    (ud : am_mul Q e o u d a) (vg : am_mul Q e o v g c)
    (ac : am_mul Q e o a c x) (bh : am_mul Q e o b h y)
    (sp : SplitAt Q e o n z u v) :
    ∃ r t, am_mul Q e o n y r ∧ am_mul Q e o z x t ∧ IntrinsicSum Q r t o := by
  have group := an_group w
  obtain ⟨j,ej⟩ := group.reversible.onto e u
  obtain ⟨k,ek⟩ := group.reversible.onto e v
  have rj := az_diff_axis w am_unit (ad_axis w ud) ej
  have rk := az_diff_axis w am_unit (ad_axis w vg) ek
  obtain ⟨l,jk,_⟩ := am_total w rj k
  have lz := (split_defect w sp.1 ej ek jk).mp sp
  obtain ⟨p,ja,_⟩ := am_total w rj a
  obtain ⟨q,kc,_⟩ := am_total w rk c
  obtain ⟨r,lx,_⟩ := am_total w (am_closed w jk rk) x
  have pr := aq_quad w jk ac ja kc lx
  have ub := removed_multiple w ej bd ud ja
  have vh := removed_multiple w ek hg vg kc
  have ny := aq_quad w ub vh sp.1 bh pr
  have rz := az_diff_axis w (ad_axis w lx) (am_null w) lz
  obtain ⟨t,zx,_⟩ := am_total w rz x
  exact ⟨r,t,ny,zx,ad_right w group lz lx zx am_zero_left⟩

/-- Reality of a nonzero real multiple reflects reality of the scalar. -/
theorem real_multiple_iff (w : rw_marked Q e o f M D P)
    (nn : am_star Q e o n n) (live : ¬ SameRow Q n o)
    (ra : Aligned Q e a) (na : am_mul Q e o n a b) :
    am_star Q e o b b ↔ am_star Q e o a a := by
  constructor
  · intro bb
    obtain ⟨u,_,au,_⟩ := am_star_total w ra
    have nu := mul_star w na nn au bb
    exact am_star_move w au am_refl ((am_cancel w live nu na).mpr am_refl)
  exact fun aa => ac_star_product w nn aa na na

/-- Read the defect of the paired coefficient directly from the
    transposed tables, with no choice of generator or cube root. -/
theorem coefficient_reality (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (nn : am_star Q e o n n) (nz : ¬ SameRow Q n o)
    (rx : Aligned Q e x) (live : ¬ SameRow Q x o) (ry : Aligned Q e y)
    (ny : am_mul Q e o n y r) (zx : am_mul Q e o z x t) (rt : IntrinsicSum Q r t o) :
    SymmetricRead Q K L y x ↔ am_star Q e o z z := by
  obtain ⟨a,ax⟩ := ap_divide w rx ry live
  have ra := ad_axis w ax
  obtain ⟨b,na,_⟩ := am_total w (ad_axis w ny) a
  have bx := am_compose w na ax ny
  obtain ⟨v,bz⟩ := (an_group w).reversible.toProbeSum.total b z
  obtain ⟨u,vx,_⟩ := am_total w (an_sum_axis w (ad_axis w bx) (ad_axis w zx) bz) x
  have uo := (an_group w).single (ad_right w (an_group w) bz bx zx vx) rt
  have vo := ((am_zero w vx).mp uo).resolve_right live
  have neg := (ag_rows w am_refl am_refl vo).mp bz
  apply (transpose_ratio w k' l' live ra (aq_comm w ax rx)).trans
  apply (real_multiple_iff w nn nz ra na).symm.trans
  exact ⟨fun self => ro_difference w self am_star_zero neg,
    fun self => ro_difference w self am_star_zero (an_swap w neg)⟩

#print axioms removed_multiple
#print axioms paired_coefficient
#print axioms real_multiple_iff
#print axioms coefficient_reality
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
