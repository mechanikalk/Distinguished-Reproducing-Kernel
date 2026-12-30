import RHCasimir

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t q u v c d z : X}

/-- For s+t=1, the shifted Casimir is the square of d=s−t.
    This identity holds before imposing reality or any endpoint test. -/
theorem shift_square (w : rw_marked Q e o f M D P)
    (st : IntrinsicSum Q s t e) (prod : am_mul Q e o s t q)
    (neg : IntrinsicSum Q q u o) (twice : IntrinsicSum Q u u v)
    (four : IntrinsicSum Q v v c) (shift : IntrinsicSum Q c e z)
    (diff : IntrinsicSum Q t d s) : am_mul Q e o d d z := by
  have g := an_group w
  have zero := g.reversible.toProbeSum.zero (ra_origin w)
  have rs := ad_axis w prod
  have rt := az_diff_axis w rs am_unit st
  have rd := az_diff_axis w rt rs diff
  obtain ⟨a,ss,_⟩ := am_total w rs s
  obtain ⟨b,tt,_⟩ := am_total w rt t
  obtain ⟨p,sd,_⟩ := am_total w rs d
  obtain ⟨r,td,_⟩ := am_total w rt d
  obtain ⟨m,dd,_⟩ := am_total w rd d
  obtain ⟨x,qq⟩ := g.reversible.toProbeSum.total q q
  obtain ⟨y,tv⟩ := g.reversible.toProbeSum.total t v
  have rev := ah_reverse w rt prod
  have sq := ag_distrib w st ss prod (am_one_right w rs)
  have qt := ag_distrib w st rev tt (am_one_right w rt)
  have qp := ag_distrib w diff prod sd ss
  have br := ag_distrib w diff tt td rev
  have rm := ad_right w g diff td dd sd
  -- x = 2st, p = sd, r = td. Then x+p=s and t+r=x.
  have xp := raq_medial w qp (zero q).2 qq (zero p).2 sq
  have tr := raq_medial w (zero q).2 br qt (zero r).1 qq
  -- v = −x, so s+v=p and y=t+v is the additive inverse of r.
  have xv := raq_medial w neg neg qq twice (zero o).1
  have sv := ro_back w (an_swap w xp) xv
  have yr := raq_medial w tr (zero v).2 tv (zero r).2 xv
  have pz := raq_medial w st four sv tv (an_swap w shift)
  have pm := ro_back w (an_swap w rm) (an_swap w yr)
  exact am_move w dd am_refl am_refl (g.single pm pz)

/-- A real shifted Casimir outside the square cone forces the
    critical-line branch and excludes the real-axis exception. -/
theorem shift_forces_line (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hc : Casimir Q e o s c) (shift : IntrinsicSum Q c e z)
    (real : am_star Q e o z z) (no : ¬ ro_real_square Q e o z) :
    (¬ am_star Q e o s s) ∧ Critical Q e o s := by
  have cr := ro_difference w am_star_one real (an_swap w shift)
  have nr : ¬ am_star Q e o s s := by
    intro ss
    obtain ⟨t,q,u,v,st,prod,neg,twice,four⟩ := hc
    obtain ⟨d,diff⟩ := (an_group w).reversible.onto t s
    have tt := ro_difference w ss am_star_one st
    exact no ⟨d,ro_difference w tt ss diff,shift_square w st prod neg twice four shift diff⟩
  exact ⟨nr,((casimir_real w pin hc).mp cr).resolve_left nr⟩

#print axioms shift_square
#print axioms shift_forces_line
/-- Conversely, the nonreal critical locus gives exactly the same
    real, nonsquare shifted Casimir. The middle point is excluded. -/
theorem shift_iff (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hc : Casimir Q e o s c) (shift : IntrinsicSum Q c e z) :
    (am_star Q e o z z ∧ ¬ ro_real_square Q e o z) ↔
      (¬ am_star Q e o s s) ∧ Critical Q e o s := by
  refine ⟨fun h => shift_forces_line w pin hc shift h.1 h.2,?_⟩
  rintro ⟨nr,line⟩
  have cr := (casimir_real w pin hc).mpr (.inr line)
  refine ⟨ap_star_add w cr am_star_one shift shift,?_⟩
  intro sq
  obtain ⟨t,q,u,v,st,prod,neg,twice,four⟩ := hc
  have g := an_group w
  have zero := g.reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨a,sa,plus⟩ := line
  have star := am_star_move w sa am_refl (g.cancel plus st am_refl)
  obtain ⟨d,diff⟩ := g.reversible.onto t s
  have dd := shift_square w st prod neg twice four shift diff
  have rd := ad_axis w dd
  obtain ⟨b,_,conj,_,_⟩ := am_star_total w rd
  obtain ⟨j,sb⟩ := g.reversible.toProbeSum.total s b
  have jt := am_star_congr w (ap_star_add w (am_star_rev w star) conj diff sb) star am_refl
  obtain ⟨p,db⟩ := g.reversible.toProbeSum.total d b
  have tp := raq_medial w diff (zero b).1 (zero t).2 db sb
  have po := g.cancel tp (zero t).2 jt
  obtain ⟨n,dn,_⟩ := am_total w rd b
  have zn := ag_distrib w ((ag_rows w am_refl am_refl po).mp db) dd dn (am_zero_right w rd)
  have zo := (ro_proper w sq (rr_norm w conj dn) zn).1
  have dz := ((am_zero w dd).mp zo).elim (fun x => x) (fun x => x)
  have st' := g.single ((ag_rows w am_refl dz am_refl).mp diff) (zero t).2
  exact nr (am_star_move w star am_refl (am_rev st'))

#print axioms shift_iff

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
