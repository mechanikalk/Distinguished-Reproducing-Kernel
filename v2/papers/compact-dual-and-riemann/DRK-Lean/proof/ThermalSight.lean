import ThermalFeedbackComparison
import SightReturn

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 14000

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b h i j n : X}

section
variable (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
include w kc lp

/-- Row agreement can be used in either argument of a full report. -/
theorem thermal_sight_move {x y u v : X} (xu : SameRow Q x u) (yv : SameRow Q y v) :
    SameCell K L x y u v := by
  obtain ⟨_,xy,_⟩ := ap_total w x y
  exact (sight_cell w kc lp).mp (hs_value_cells w kc lp xy (ap_compat w xy xu yv am_refl))

/-- The unit and its own compact diagonal suffice to distinguish all scalar
    rows. A second collision would force the square of that diagonal to be
    the unit, contradicting the strict increase of squared radius. -/
theorem thermal_sight_peak (two : IntrinsicSum Q e e i) (three : IntrinsicSum Q i e j)
    (cube : hs_cube Q e o i h) (ra : Aligned Q e a) (rb : Aligned Q e b) :
    SameRow Q a b ↔ SameCell K L a e b e ∧ SameCell K L a h b h := by
  constructor
  · intro ab
    exact ⟨thermal_sight_move w kc lp ab am_refl,thermal_sight_move w kc lp ab am_refl⟩
  rintro ⟨one,peak⟩
  have first := hs_match_tables kc lp ((sight_cell w kc lp).mpr one)
  rcases hs_match_ambiguity w two three (ap_scalar w ra) (ap_scalar w rb) first with ab|⟨_,ab⟩
  · exact ab
  obtain ⟨c,ii,ic⟩ := cube
  have pi := ro_rise w (ro_unit w).1 (ro_unit w) two
  have ph := ro_times w pi (ro_times w pi pi ii) ic
  have sh := ro_self w ph.1
  have rh := am_star_axis w sh
  obtain ⟨_,ha,_⟩ := am_total w rh a
  obtain ⟨_,hb,_⟩ := am_total w rh b
  have second := hs_match_tables kc lp ((sight_cell w kc lp).mpr peak)
  rcases hs_match_ambiguity w two three (hs_pair_product w sh (aq_comm w ha ra))
      (hs_pair_product w sh (aq_comm w hb rb)) second with eq|⟨_,again⟩
  · exact (am_cancel w ph.2 ha hb).mpr eq
  obtain ⟨s,hh,_⟩ := am_total w rh h
  obtain ⟨_,sj,_⟩ := am_total w (am_closed w hh rh) j
  have eq := am_congr w again (aq_quad w hh ab ha hb sj) am_refl am_refl
  have pj := ro_rise w pi.1 (ro_unit w) three
  have es := (am_cancel w pj.2 (am_one_right w (am_star_axis w (ro_self w pj.1)))
    (aq_comm w sj (am_star_axis w (ro_self w pj.1)))).mpr eq
  obtain ⟨_,_,hs,high,_⟩ := thermal_radius_step w (ap_scalar w am_unit) two ii ic
  exact (ro_strict w high (am_trans es (ap_unique w (hs_pair_product w sh hh) hs))).elim

/-- The exceptional rows agree on all initial probes. A generated stage
    separates them exactly when it contains the first diagonal. At that
    point its comparisons distinguish every scalar row. -/
theorem thermal_sight_stage (two : IntrinsicSum Q e e i) (three : IntrinsicSum Q i e j)
    (cube : hs_cube Q e o i h) (ra : Aligned Q e a) (rb : Aligned Q e b)
    (ne : ¬ SameRow Q a b) (one : SameCell K L a e b e)
    {U : X → Prop} (run : PairedAfter Q e o K L n U) :
    let F := PairedOutputs Q e o K L
    F U h ∧
    (U h ↔ ∃ t, U t ∧ ¬ SameRow Q e t) ∧
    (U h ↔ ∃ t, U t ∧ ¬ SameCell K L a t b t) ∧
    (U h ↔ ∀ x y, Aligned Q e x → Aligned Q e y →
      (SameRow Q x y ↔ ∀ t, U t → SameCell K L x t y t)) := by
  intro F
  have init : PairedAfter Q e o K L o (SameRow Q e) := fun _ start _ => start o am_refl
  have ue := (thermal_pair_keep w kc lp run).1 e am_refl
  have split : ¬ SameCell K L a h b h :=
    fun eq => ne ((thermal_sight_peak w kc lp two three cube ra rb).mpr ⟨one,eq⟩)
  have old : ∀ t, SameRow Q e t → SameCell K L a t b t := by
    intro t et
    have ae := thermal_sight_move w kc lp (am_refl (x:=a)) et
    have be := thermal_sight_move w kc lp (am_refl (x:=b)) et
    exact ⟨fun k => (ae.1 k).symm.trans ((one.1 k).trans (be.1 k)),
      fun l => (ae.2 l).symm.trans ((one.2 l).trans (be.2 l))⟩
  have cut := thermal_paired_cut w kc lp init n U run
  have hit : K e e h := by
    obtain ⟨c,ii,ic⟩ := cube
    exact (kc _ _ _).mpr ⟨e,ap_scalar w am_unit,i,c,two,ii,ic⟩
  have first : F (SameRow Q e) h := .inl ⟨e,e,am_refl,am_refl,hit⟩
  have later : (∃ t, U t ∧ ¬ SameRow Q e t) → U h := by
    rintro ⟨t,ut,new⟩
    exact (cut.resolve_left (fun sub => new (sub t ut))) h first
  refine ⟨.inl ⟨e,e,ue,ue,hit⟩,⟨fun uh => ⟨h,uh,fun eh => split (old h eh)⟩,later⟩,
    ⟨fun uh => ⟨h,uh,split⟩,?_⟩,?_⟩
  · rintro ⟨t,ut,diff⟩
    exact later ⟨t,ut,fun et => diff (old t et)⟩
  constructor
  · intro uh x y rx ry
    exact ⟨fun xy _ _ => thermal_sight_move w kc lp xy am_refl,
      fun tests => (thermal_sight_peak w kc lp two three cube rx ry).mpr ⟨tests e ue,tests h uh⟩⟩
  intro complete
  exact (cut.resolve_left (fun sub => ne ((complete a b ra rb).mpr
    (fun t ut => old t (sub t ut))))) h first

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
