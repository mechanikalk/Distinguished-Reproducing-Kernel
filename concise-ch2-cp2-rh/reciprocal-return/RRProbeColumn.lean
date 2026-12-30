import RRProbeRatio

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

variable {h : X} {K W : X → X → X → Prop}

/-- Once t is read at the unit, all scalar input rows act by their
    first-slot products with t, on this same probe. -/
theorem rr_probe_factor (w : rw_marked Q e o f M D P)
    (et : ap_value Q e o e p t) (ru : Aligned Q e u) :
    ap_value Q e o u p x ↔ am_mul Q e o u t x := by
  constructor
  · intro px
    obtain ⟨z,uz,_⟩ := am_total w ru t
    exact am_move w uz am_refl am_refl
      (ap_unique w (ap_linear w et (am_one_right w ru) uz) px)
  exact fun ux => ap_linear w et (am_one_right w ru) ux

/-- For any complementary split into two products, the probes giving
    those children are exactly the probes reading t at the unit. -/
theorem rr_probe_column (w : rw_marked Q e o f M D P)
    (uv : IntrinsicSum Q u v e) (ux : am_mul Q e o u t x)
    (vy : am_mul Q e o v t y) :
    ap_value Q e o e p t ↔ (ap_value Q e o u p x ∧ ap_value Q e o v p y) := by
  exact ⟨fun et => ⟨(rr_probe_factor w et (ad_axis w ux)).mpr ux,
      (rr_probe_factor w et (ad_axis w vy)).mpr vy⟩,
    fun pair => ap_add w pair.1 pair.2 uv (ad_right w (an_group w) uv ux vy am_one_left)⟩

/-- All columns over the same scalar value. Their axis component is
    fixed. Any component silent at the unit may be added. A distinct
    second column is supplied by the recovered second direction. -/
def RRProbeColumns (Q : X → X → Prop) (e o t : X) : Prop :=
  ∃ q, am_star Q e o t q ∧ ap_value Q e o e q t ∧
    (∀ p, ap_value Q e o e p t ↔ ∃ h, ap_value Q e o h e o ∧ IntrinsicSum Q q h p) ∧
    (∀ p, Aligned Q e p → (ap_value Q e o e p t ↔ SameRow Q p q)) ∧
    (∃ p, ap_value Q e o e p t ∧ ¬ SameRow Q p q) ∧
    (∀ p u x, ap_value Q e o e p t → Aligned Q e u →
      (ap_value Q e o u p x ↔ am_mul Q e o u t x)) ∧
    ∀ p u v x y, IntrinsicSum Q u v e → am_mul Q e o u t x → am_mul Q e o v t y →
      (ap_value Q e o e p t ↔ (ap_value Q e o u p x ∧ ap_value Q e o v p y))

theorem rr_probe_columns (w : rw_marked Q e o f M D P)
    (rt : Aligned Q e t) : RRProbeColumns Q e o t := by
  have g := an_group w
  have zero := g.reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨q,rq,tq,qt,_⟩ := am_star_total w rt
  have eq := ap_scalar w rq
  have fibre : ∀ p, ap_value Q e o e p t ↔
      ∃ h, ap_value Q e o h e o ∧ IntrinsicSum Q q h p := by
    intro p
    constructor
    · intro pt
      obtain ⟨h,qh⟩ := g.reversible.onto q p
      obtain ⟨a,ha,_⟩ := ap_total w h e
      obtain ⟨b,qa⟩ := g.reversible.toProbeSum.total q a
      have bq := ap_unique w (ap_add w eq ha qh qa) (ap_swap w pt tq)
      have ao := g.cancel qa (zero q).2 bq
      exact ⟨h,ap_compat w ha am_refl am_refl ao,qh⟩
    rintro ⟨h,he,qh⟩
    exact ap_swap w (ap_add w eq he qh (zero q).2) qt
  refine ⟨q,tq,hs_pair_product w tq am_one_left,fibre,?_,?_,
    fun _ _ _ => rr_probe_factor w,fun _ _ _ _ _ => rr_probe_column w⟩
  · intro p rp
    constructor
    · intro pt
      have ne : ¬ Origin Q e := fun h => am_one_live w ((am_is_zero w).mp h)
      exact ap_sep w rp rq (ap_equal w ne (ap_swap w pt tq) eq)
    intro pq
    exact hs_pair_product w (am_star_move w tq am_refl (am_rev pq)) am_one_left
  obtain ⟨p,qf⟩ := g.reversible.toProbeSum.total q f
  have fe : ap_value Q e o f e o :=
    (ap_coordinates w (zero f).1 am_one_left (am_star_axis w am_star_zero)).1
  exact ⟨p,(fibre p).mpr ⟨f,fe,qf⟩,fun pq =>
    rsl_nf w ((am_is_zero w).mpr (g.cancel qf (zero q).2 pq))⟩

#print axioms rr_probe_factor
#print axioms rr_probe_column
#print axioms RRProbeColumns
#print axioms rr_probe_columns
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

