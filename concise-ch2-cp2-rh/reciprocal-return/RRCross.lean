import RHCutTerm

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}

/-- Read v and u against the same arbitrary column. Compare with
    the mixed entry returned by the two tables. No prescribed weight. -/
def RRThrough (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (u v c : X) : Prop :=
  ∀ p a b g, hs_decode Q e K L v p a → hs_decode Q e K L u p b →
    hs_decode Q e K L v u g →
    ∃ z, am_mul Q e o c a z ∧ am_mul Q e o g b z

/-- Equality at the unit column propagates to every column. -/
theorem rr_through_unit (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ru : Aligned Q e u) (rv : Aligned Q e v) (mix : ap_value Q e o v u g) :
    RRThrough Q e o K L u v c ↔ ∃ z, am_mul Q e o c v z ∧ am_mul Q e o g u z := by
  constructor
  · intro all
    exact all e v u g ((hs_decode_pair w kc lc am_refl).mp (ap_scalar w rv))
      ((hs_decode_pair w kc lc am_refl).mp (ap_scalar w ru))
      ((hs_decode_pair w kc lc am_refl).mp mix)
  · rintro ⟨z,cv,gu⟩ p a b d va ub vd
    have gd := ap_unique w mix ((hs_decode_pair w kc lc am_refl).mpr vd)
    obtain ⟨s,ca,_⟩ := am_total w (ad_axis w cv) a
    obtain ⟨t,gb,_⟩ := am_total w (ad_axis w gu) b
    have st := ap_unique w
      (ap_linear w ((hs_decode_pair w kc lc am_refl).mpr va) cv ca)
      (ap_linear w ((hs_decode_pair w kc lc am_refl).mpr ub) gu gb)
    exact ⟨s,ca,am_move w gb gd am_refl (am_rev st)⟩

/-- Cancellation requires liveness only of the comparison row.
    The proposed coefficient need not be real, aligned or positive. -/
theorem rr_cross (w : rw_marked Q e o f M D P)
    (ru : Aligned Q e u) (rv : Aligned Q e v) (nv : ¬ SameRow Q v o)
    (uv : am_mul Q e o u v g) :
    (∃ z, am_mul Q e o c v z ∧ am_mul Q e o g u z) ↔ am_mul Q e o u u c := by
  obtain ⟨z,ug,_⟩ := am_total w ru g
  have gu := aq_comm w ug (am_closed w uv rv)
  constructor
  · rintro ⟨y,cv,gy⟩
    obtain ⟨h,uu,_⟩ := am_total w ru u
    have vh := aq_comm w (am_compose w uu uv ug) rv
    have vc := aq_comm w cv rv
    have hc := (am_cancel w nv vh vc).mpr (am_congr w gu gy am_refl am_refl)
    exact am_move w uu am_refl am_refl hc
  · intro uu
    exact ⟨z,am_compose w uu uv ug,gu⟩

theorem rr_through_iff (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (su : am_star Q e o u u) (rv : Aligned Q e v) (nv : ¬ SameRow Q v o) :
    RRThrough Q e o K L u v c ↔ am_mul Q e o u u c := by
  have ru := am_star_axis w su
  obtain ⟨g,uv,_⟩ := am_total w ru v
  have mix := hs_pair_product w su (aq_comm w uv rv)
  exact (rr_through_unit w kc lc ru rv mix).trans (rr_cross w ru rv nv uv)

/-- The diagonal itself is an output. This proof has no dependency
    on any definition of an arithmetic series. -/
theorem rr_diagonal (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (su : am_star Q e o u u) :
    hs_decode Q e K L u u c ↔ am_mul Q e o u u c := by
  constructor
  · intro rd
    obtain ⟨h,uu,_⟩ := am_total w (am_star_axis w su) u
    have hc := ap_unique w (hs_pair_product w su uu) ((hs_decode_pair w kc lc am_refl).mpr rd)
    exact am_move w uu am_refl am_refl hc
  · intro uu
    exact (hs_decode_pair w kc lc am_refl).mp (hs_pair_product w su uu)

#print axioms RRThrough
#print axioms rr_through_unit
#print axioms rr_cross
#print axioms rr_through_iff
#print axioms rr_diagonal

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
