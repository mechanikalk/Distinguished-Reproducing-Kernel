import ThermalTail
import RHCycleNormalize

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g B U V : X}

/-- Test the product of the shell reading and the origin amplitude.
    For a/b, clear the denominator instead of extracting a b-th root.
    Neither an exponent two nor a threshold appears in the test. -/
def AmplitudeDecay (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (a b : X) : Prop :=
  ∀ m, ro_positive Q e o m → ∃ n, ro_positive Q e o n ∧
    ∀ x d j p z v u s, K x x d → ResponseShell Q e o L d j →
      Amplitude Q e o K x o p → ro_less Q e o n d →
      am_mul Q e o m j z → rpow_at Q e o z b v → rpow_at Q e o p a u →
      am_mul Q e o v u s → ro_less Q e o s e

/-- Normalize at the origin on rows. Every reading is positive and
    its square is the reciprocal compact diagonal. -/
theorem thermal_amplitude (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z) (kd : K x x d) :
    (∃ p, Amplitude Q e o K x o p) ∧
    ∀ p, Amplitude Q e o K x o p → ro_positive Q e o p ∧
      ∃ g, am_mul Q e o p p g ∧ am_mul Q e o g d e := by
  have xo := (k' x o e).mpr (ac_unit w (ap_null w (ra_origin w) x)).1
  have oo := (k' o o e).mpr (ac_unit w (ap_zero w o)).1
  obtain ⟨axis,single,total⟩ := compact_entries w k'
  obtain ⟨d',kd',pd'⟩ := total x
  have pd := ro_pos_transfer w pd' (single _ _ _ _ kd' kd)
  constructor
  · have root : ∃ a, ro_positive Q e o a ∧ am_mul Q e o a a d := by
      obtain ⟨t,st,tt⟩ := pd.1
      rcases ro_trichotomy w st with z|pos|⟨b,pb,tb⟩
      · exact False.elim (pd.2 ((am_zero w tt).mpr (.inl z)))
      · exact ⟨t,pos,tt⟩
      have neg : hs_sign Q o false t b := tb
      exact ⟨b,pb,signed_product_cancel w (ad_axis w tt) (ad_axis w tt) tt neg neg⟩
    obtain ⟨a,pa,aa⟩ := root
    obtain ⟨p,_,_,_,_,pa',_⟩ := am_inverse w (ad_axis w aa) pa.2
    exact ⟨p,a,e,a,e,⟨d,kd,pa,aa⟩,⟨e,oo,ro_unit w,am_one_left⟩,
      am_one_right w (ad_axis w aa),xo,pa'⟩
  rintro p ⟨a,b,t,c,⟨i,ki,pa,aa⟩,⟨j,kj,pb,bb⟩,ab,kc,pt⟩
  have ad := am_move w aa am_refl am_refl (single _ _ _ _ ki kd)
  have be := am_move w bb am_refl am_refl (single _ _ _ _ kj oo)
  have tt := aq_quad w ad be ab ab (am_one_right w (axis _ _ _ kd))
  have unit := am_move w pt am_refl am_refl (single _ _ _ _ kc xo)
  obtain ⟨g,pp,_⟩ := am_total w (ad_axis w pt) p
  exact ⟨inverse_positive w (ro_times w pa pb ab) (am_reverse w unit),
    g,pp,aq_quad w unit unit pp tt am_one_left⟩

theorem thermal_square_lt (w : rw_marked Q e o f M D P)
    (ps : ro_positive Q e o s) (ss : am_mul Q e o s s t) :
    ro_less Q e o s e ↔ ro_less Q e o t e := by
  have cmp := ro_dilate w ps ss (am_one_right w (ad_axis w ss))
  refine ⟨fun lt => ro_trans w (cmp.mp lt) lt,?_⟩
  intro te
  rcases ro_total w (ro_self w ps.1) am_star_one with eq|lt|gt
  · exact False.elim (ro_strict w te (am_congr w ss am_one_left eq eq))
  · exact lt
  exact False.elim (ro_reverse w te (ro_trans w gt
    ((ro_dilate w ps (am_one_right w (ad_axis w ss)) ss).mp gt)))

/-- Squaring the actual amplitude comparison doubles the shell power.
    The product of the two sides has been scaled in the same unit. -/
theorem thermal_square_test (w : rw_marked Q e o f M D P)
    (pz : ro_positive Q e o z) (pp : ro_positive Q e o p)
    (pg : am_mul Q e o p p g) (gd : am_mul Q e o g d e)
    (bb : IntrinsicSum Q b b B)
    (zb : rpow_at Q e o z b v) (pa : rpow_at Q e o p a u)
    (vu : am_mul Q e o v u s) (zB : rpow_at Q e o z B V) (da : rpow_at Q e o d a U) :
    ro_less Q e o s e ↔ ro_less Q e o V U := by
  have vv := (rpow_add_iff w zb zb bb).mp zB
  obtain ⟨k,uu,_⟩ := am_total w (rpow_axis w pa) u
  have gk := (rpow_product w pg pa pa).mpr uu
  have ku := (rpow_product w gd gk da).mp (rpow_unit w (rpow_count pa))
  have pv := rpow_positive w pz zb
  have pu := rpow_positive w pp pa
  obtain ⟨t,ss,_⟩ := am_total w (am_closed w vu (rpow_axis w pa)) s
  have scaled := aq_quad w vu vu vv uu ss
  exact (thermal_square_lt w (ro_times w pv pu vu) ss).trans
    (ro_dilate w (ro_times w pu pu uu) (aq_comm w scaled (ad_axis w ku)) ku).symm

#print axioms AmplitudeDecay
#print axioms thermal_amplitude
#print axioms thermal_square_lt
#print axioms thermal_square_test
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
