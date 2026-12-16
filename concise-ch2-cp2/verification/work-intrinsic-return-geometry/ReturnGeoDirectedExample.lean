import ReturnGeoDirectedPlane
import ReturnGeoIndependence


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}


variable {J : X → X → Prop} {S : X → Prop}

variable {M N : X → X → Prop}

/-- A column permutation carries a fresh incidence witness back
    to the same step of the original sequence of observed rows. -/
theorem ge_direct_growth (p : ge_direct_map Q J) (h : rb_constraints Q e o) (neq : e≠o) :
    let R := ge_direct_twist Q J
    ∃ S : Nat → X → Prop, S 0 o ∧ ∀ i,
      (∀ x, S i x → S (i+1) x) ∧
      ∃ y t, S (i+1) y ∧ R y t ∧ ∀ x, S i x → ¬ R x t := by
  obtain ⟨U,so,grow⟩ := (rr_extension h).mp ((rr_distinct h).mpr neq)
  refine ⟨U,so,?_⟩
  intro i
  obtain ⟨old,y,t,sy,yt,off⟩ := grow i
  obtain ⟨u,tu⟩ := p.1 t
  exact ⟨old,y,u,sy,⟨t,p.2.1 tu,yt⟩,fun x hx edge =>
    off x hx ((ge_direct_read p (p.2.1 tu)).mp edge)⟩

theorem ge_direct_witness {neg : X → X} (inv : ∀ x, neg (neg x)=x)
    (pairSign : sc_pair Q (fun x y => y=neg x) (fun x y => y=neg x))
    (h : rb_constraints Q e o) (neq : e≠o)
    (sep : ∀ {a b}, SameRow Q a b → a=b) (dec : ∀ x, Q x (neg x) ∨ ¬ Q x (neg x))
    (unit : Q e (neg e)) (off : ¬ Q f (neg f)) (hit : Q e (neg f)) (back : ¬ Q f e) :
    let R := ge_direct_twist Q (ge_direct_sign Q neg)
    ge_direct_test R e o ∧ ge_shift R e o ∧ ge_axis R e o ∧
      (∀ x, ∃ y D, Bridge R R D ∧ D x y ∧ Aligned R e y ∧ ge_cross R e D D) ∧
      R e f ∧ ¬ R f e ∧
      (∀ x, Origin R x ↔ x=o) ∧ (∀ x, ¬ R x x) ∧
      (∀ x y, SameRow R x y → x=y) ∧
      (∃ S : Nat → X → Prop, S 0 o ∧ ∀ i,
        (∀ x, S i x → S (i+1) x) ∧
        ∃ y t, S (i+1) y ∧ R y t ∧ ∀ x, S i x → ¬ R x t) ∧
      ∃ A B : Nat → X → Prop, (∀ i, ∃ x t, A i x ∧ B i t) ∧
        (∀ i x y, A i x → A i y → x=y) ∧
        ∀ i j x t, A i x → B j t → (R x t ↔ i=j) := by
  have p := ge_direct_sign_map inv pairSign sep dec
  obtain ⟨test,forward,reverse,matching⟩ := ge_direct_apply inv pairSign h neq sep dec unit off hit back
  have zero := (rr_unique h back).2.1
  obtain ⟨shift,axis,turn⟩ := ge_without_sym p h neq sep test forward
  refine ⟨test,shift,axis,turn,forward,reverse,fun x => (ge_direct_org p).trans (zero x),?_,
    fun _ _ row => sep ((ge_direct_rows p).mp row),ge_direct_growth p h neq,matching⟩
  rintro x ⟨y,(⟨_,rfl⟩|⟨silent,rfl⟩),xy⟩
  · exact rb_no_loop h (rr_moves h neq) _ xy
  exact silent xy

open Concise.ClaudeModel Concise.ClaudeModel.Fld Concise.FieldModel

/-- A closed example on the countable complex model. Negating just
    the nonunit columns retains the shift, synchronous walks, turns
    and an infinite matching, but loses symmetry at e and (1,1). -/
theorem ge_direct_complex :
    ∃ (Y : Type) (R : Y → Y → Prop) (e o f : Y),
      e≠o ∧ ge_direct_test R e o ∧ ge_shift R e o ∧ ge_axis R e o ∧
      (∀ x, ∃ y D, Bridge R R D ∧ D x y ∧ Aligned R e y ∧ ge_cross R e D D) ∧
      R e f ∧ ¬ R f e ∧
      (∀ x, Origin R x ↔ x=o) ∧ (∀ x, ¬ R x x) ∧
      (∀ x y, SameRow R x y → x=y) ∧
      (∃ S : Nat → Y → Prop, S 0 o ∧ ∀ i,
        (∀ x, S i x → S (i+1) x) ∧
        ∃ y t, S (i+1) y ∧ R y t ∧ ∀ x, S i x → ¬ R x t) ∧
      ∃ A B : Nat → Y → Prop, (∀ i, ∃ x t, A i x ∧ B i t) ∧
        (∀ i x y, A i x → A i y → x=y) ∧
        ∀ i j x t, A i x → B j t → (R x t ↔ i=j) := by
  let C := Euclid.Complex
  let I := (Concise.ClaudeModel.Q : Pt C → Pt C → Prop)
  have st : Start I pe pf po := model_start
  obtain ⟨r,heat,asym⟩ := PolarLift.polar_model_total
  have joint : positive_joint (Entries (compactPoint (F:=Euclid.Complex))) :=
    ⟨asym,_,_,r.1.1,(positive_ladder_iff r).mpr heat⟩
  have rep : rl_round I pe po :=
    (bn_move_round (ReflectionExamples.model_frame C).2 _ _).mpr
      ((rl_history r).mpr ((script_sign_history_iff r).mpr joint))
  have h := rb_conditions (ir_relax.mp (sc_base_of st)).2 (sc_cycle_of st rep)
  obtain ⟨unit,off,hit,back⟩ := ge_direct_constants (F:=C)
  have dec (x : Pt C) : I x (ge_direct_neg x) ∨ ¬ I x (ge_direct_neg x) :=
    Fld.dec _ _
  exact ⟨Pt C,_,pe,po,(𝟙,𝟙),pe_ne,ge_direct_witness ge_direct_inv
    ge_direct_motion_sign h pe_ne row_inj dec unit off hit back⟩

#print axioms ge_direct_growth
#print axioms ge_direct_witness
#print axioms ge_direct_complex
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
