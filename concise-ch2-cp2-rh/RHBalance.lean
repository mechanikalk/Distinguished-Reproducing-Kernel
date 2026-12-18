import Arithmetic
import Geometry

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop} {e o f s t a b m n q : X}

/-- Conjugation preserves the split of the selected unit. -/
theorem conjugate_split (w : rw_marked Q e o f M D P)
    (st : IntrinsicSum Q s t e) (sa : am_star Q e o s a) (tb : am_star Q e o t b) :
    IntrinsicSum Q a b e := by
  obtain ⟨j,ab⟩ := (an_group w).reversible.toProbeSum.total a b
  have je := am_star_congr w (ap_star_add w sa tb st ab) am_star_one am_refl
  exact (ag_rows w am_refl am_refl je).mp ab

/-- The fixed point of reflected conjugation is exactly the intrinsic
    critical line, expressed by the scalar and its conjugate summing to one. -/
theorem partner_fixed (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (st : IntrinsicSum Q s t e) (sa : am_star Q e o s a) (tb : am_star Q e o t b) :
    s = b ↔ IntrinsicSum Q s a e := by
  have ab := conjugate_split w st sa tb
  constructor
  · rintro rfl
    exact an_swap w ab
  intro line
  exact pin (rw_exact pin (am_star_axis w (am_star_rev w tb)))
    ((an_group w).cancel (an_swap w line) ab am_refl)

/-- Opposite channel weights agree exactly on the critical line.
    Adding the same mixed term s·conj(t) gives s and conj(t). -/
theorem channel_balance (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (st : IntrinsicSum Q s t e) (sa : am_star Q e o s a) (tb : am_star Q e o t b)
    (sm : am_mul Q e o s a m) (tn : am_mul Q e o t b n) :
    m = n ↔ IntrinsicSum Q s a e := by
  have rs := am_star_axis w sa
  have rb := am_star_axis w (am_star_rev w tb)
  obtain ⟨h,sh,_⟩ := am_total w rs b
  have first := an_swap w
    (ag_distrib w (conjugate_split w st sa tb) sm sh (am_one_right w rs))
  have second := ag_distrib w st (ah_reverse w rb sh) (ah_reverse w rb tn)
    (am_one_right w rb)
  apply Iff.trans _ (partner_fixed w pin st sa tb)
  constructor
  · rintro rfl
    exact pin (rw_exact pin rb) ((an_group w).single first second)
  rintro rfl
  exact pin (rw_exact pin (am_closed w tn rb)) ((an_group w).cancel first second am_refl)

/-- A fixed sum and a fixed product determine an unordered pair.
    This uses neither conjugation nor a spectral condition. -/
theorem sum_product_fibre (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    {k : X} (rk : Aligned Q e k) (st : IntrinsicSum Q s t k) (ab : IntrinsicSum Q a b k)
    (prod : am_mul Q e o s t q) (ba : am_mul Q e o b a q) :
    s = a ∨ s = b := by
  have rs := ad_axis w prod
  have rb := ad_axis w ba
  have ra := az_diff_axis w rb rk (an_swap w ab)
  have g := an_group w
  obtain ⟨d,sd⟩ := g.reversible.onto s a
  have rd := az_diff_axis w rs ra sd
  have bd := az_difference w ab st sd
  obtain ⟨h,sh,_⟩ := am_total w rs b
  obtain ⟨u,su,_⟩ := am_total w rs d
  obtain ⟨v,bv,_⟩ := am_total w rb d
  have uv := g.cancel (ag_distrib w bd sh su prod)
    (ag_distrib w sd (ah_reverse w rb sh) bv ba) am_refl
  obtain ⟨x,bx⟩ := g.reversible.onto b s
  obtain ⟨y,dy,_⟩ := am_total w rd x
  have vy := ag_distrib w bx (ah_reverse w rd bv) dy (ah_reverse w rd su)
  have zero := g.reversible.toProbeSum.zero (ra_origin w)
  have yz := g.cancel vy (zero v).2 uv
  rcases (am_zero w dy).mp yz with dz | xz
  · have ss := (ag_rows w am_refl dz am_refl).mp sd
    exact .inl (pin (rw_exact pin ra) (g.single (zero s).2 ss))
  have bs := (ag_rows w am_refl xz am_refl).mp bx
  exact .inr (pin (rw_exact pin rb) (g.single bs (zero b).2))

theorem split_fibre (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (st : IntrinsicSum Q s t e) (ab : IntrinsicSum Q a b e)
    (prod : am_mul Q e o s t q) (ba : am_mul Q e o b a q) :
    s = a ∨ s = b :=
  sum_product_fibre w pin am_unit st ab prod ba

/-- The two complementary factors have product q. The ordinary Casimir
    is −4q. The real locus of q has two components, including the real axis. -/
theorem normalized_casimir_real (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (st : IntrinsicSum Q s t e) (sa : am_star Q e o s a) (tb : am_star Q e o t b)
    (prod : am_mul Q e o s t q) :
    am_star Q e o q q ↔ s = a ∨ IntrinsicSum Q s a e := by
  have rt := am_star_axis w tb
  have ra := am_star_axis w (am_star_rev w sa)
  have rb := am_star_axis w (am_star_rev w tb)
  have ab := conjugate_split w st sa tb
  have g := an_group w
  constructor
  · intro real
    obtain ⟨p,bap,_⟩ := am_total w rb a
    have ba := am_move w bap am_refl am_refl
      (am_star_congr w (am_anti w sa tb prod bap) real am_refl)
    rcases split_fibre w pin st ab prod ba with eq|eq
    · exact .inl eq
    exact .inr ((partner_fixed w pin st sa tb).mp eq)
  rintro (rfl|line)
  · have eq : t = b := pin (rw_exact pin rb) (g.cancel st ab am_refl)
    subst b
    exact am_anti w sa tb prod (ah_reverse w rt prod)
  have eq : t = a := pin (rw_exact pin ra) (g.cancel st line am_refl)
  have sb := (partner_fixed w pin st sa tb).mpr line
  subst a
  subst b
  exact am_anti w sa tb prod prod

#print axioms conjugate_split
#print axioms partner_fixed
#print axioms channel_balance
#print axioms sum_product_fibre
#print axioms split_fibre
#print axioms normalized_casimir_real

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
