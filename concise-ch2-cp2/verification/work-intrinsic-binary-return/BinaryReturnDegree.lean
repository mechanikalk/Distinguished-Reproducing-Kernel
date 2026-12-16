import BinaryReturnOpposite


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

variable {M N : X → X → Prop}

/-- For a returned diagonal label d, even an unrestricted point
    j can serve as the exponent of two only at three. -/
theorem br_width (h : br_law Q e f o) (one : rl_once Q e o)
    (cell : br_table Q e f o e e d) (two : Projective.plus Q e e e t) (j : X) :
    Projective.exponent Q e t j d ↔ Projective.plus Q e t e j := by
  obtain ⟨i,r⟩ := br_realizes h one
  have p := r.spine
  obtain ⟨anc,comm⟩ := (commute_presents p).mp r.presents
  have ab : Abelian Q e i := (commute_abelian p).mp comm
  have add := p.incidence.projective_plus p.moves
  have mul := p.incidence.projective_times p.moves
  have tick := (add _ _ _).mp two
  obtain ⟨b,u,_,sq,cu⟩ := (column_value p (.inl rfl) d).mp ((r.dual _ _ _).mp cell)
  obtain rfl := p.incidence.single p.moves tick ((add _ _ _).mp u)
  have stop := (end_iff p anc ab tick ((mul _ _ _).mp sq) ((mul _ _ _).mp cu)).mpr rfl
  exact (end_width p anc ab tick stop).trans (add _ _ _).symm

/-- A competing survey can choose its own transverse axis.
    One common output at the unit suffices for full agreement. -/
theorem br_survey (h : br_law Q e f o) (one : rl_once Q e o)
    (g : SurveyInput Q K e i o) :
    let A := br_table Q e f o
    (OrbitReturn Q K e i o ↔ Agree K A) ∧
    (Agree K A ↔ ∃ d, A e e d ∧ K e e d) := by
  intro A
  obtain ⟨_,r⟩ := br_realizes h one
  have all : OrbitReturn Q K e i o → Agree K A := by
    intro w
    have k : RealizesTable Q e i o K := ⟨g.near.datum w,g.near.edges⟩
    exact (k.unique r).2
  have hit : Agree K A → ∃ d, A e e d ∧ K e e d := by
    intro v
    obtain ⟨d,l⟩ := (h.2.1 e).1
    exact ⟨d,l,(v _ _ _).mpr l⟩
  have back : (∃ d, A e e d ∧ K e e d) → OrbitReturn Q K e i o := by
    rintro ⟨d,l,k⟩
    obtain ⟨j,m,v⟩ := (survey_index.mp g).2
    have p := g.near.spine
    obtain ⟨t,two⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin
      (show Radial Q e e from .inl rfl) (.inl rfl)
    have sum := p.incidence.projective_plus p.moves
    have ex := (degree_diagonal p g.near.anchor g.near.abelian two m _).mp ((v _ _ _).mp k)
    exact (degree_selection g two m v).mpr ((sum _ _ _).mp
      ((br_width h one l ((sum _ _ _).mpr two) j).mp ex))
  exact ⟨⟨all,fun v => back (hit v)⟩,hit,fun v => all (back v)⟩

theorem br_degree (h : br_law Q e f o) (one : rl_once Q e o)
    (st : Start Q e i o) (two : Projective.plus Q e e e t) (m : SuccessorPoint Q e j) :
    Agree (AtIndex Q e i o j) (br_table Q e f o) ↔ Projective.plus Q e t e j := by
  have g := at_index (dual_tests_start.mpr st) m
  have add := g.near.spine.incidence.projective_plus g.near.spine.moves
  exact (br_survey h one g).1.symm.trans
    ((degree_selection g ((add _ _ _).mp two) m (fun _ _ _ => Iff.rfl)).trans (add _ _ _).symm)

#print axioms br_width
#print axioms br_survey
#print axioms br_degree
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
