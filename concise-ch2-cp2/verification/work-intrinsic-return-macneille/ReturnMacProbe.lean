import ReturnMacDense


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


variable {L : X → X → X → Prop}
variable {s n g : X}


variable {A B : X → X → X → X → Prop} {r q : X}

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}

/-- If an alleged bound misses some member of the cut, density gives
    a generated member that it also misses. -/
theorem mc_lower_probes (h : rf_law Q e o) (s : Start Q e f o) (bd : hr_bounded Q e f)
    (u : mc_state Q e f U) :
    lub_upper Q e f (fun a => cb_constructible Q e f o a ∧ U a) b ↔
      lub_upper Q e f U b := by
  constructor
  · rintro ⟨fb,probe⟩
    refine ⟨fb,?_⟩
    intro x ux
    have fx := mc_fixed u ux
    rcases lub_cases h s fb fx with bx|xb
    · obtain ⟨a,ca,ba,ax⟩ := mc_dense h s bd fb fx bx
      exact False.elim (lub_absurd s ba (probe a ⟨ca,mc_down s u ux (lub_le s ax)⟩))
    exact xb
  exact fun bound => ⟨bound.1,fun a ha => bound.2 a ha.2⟩

/-- Generated upper bounds suffice to test every self-adjoint point
    for membership in the cut. -/
theorem mc_upper_probes (h : rf_law Q e o) (s : Start Q e f o) (bd : hr_bounded Q e f)
    (u : mc_state Q e f U) (fx : Adjoint Q e f x x) :
    U x ↔ ∀ b, cb_constructible Q e f o b → lub_upper Q e f U b → NormBelow Q e f x b := by
  refine ⟨fun ux _ _ up => up.2 x ux,?_⟩
  intro probe
  refine (u.2.2 x).mpr ⟨fx,?_⟩
  intro b ub
  rcases lub_cases h s ub.1 fx with bx|xb
  · obtain ⟨a,ca,ba,ax⟩ := mc_dense h s bd ub.1 fx bx
    have ua : lub_upper Q e f U a := ⟨cb_real s ca,fun z uz =>
      norm_trans s.1.spine s.from_contact (ub.2 z uz) (lub_le s ba)⟩
    exact False.elim (lub_absurd s ax (probe a ca ua))
  exact xb

/-- Inclusion on generated members already implies inclusion of the cuts. -/
theorem mc_compare (h : rf_law Q e o) (s : Start Q e f o) (bd : hr_bounded Q e f)
    (u : mc_state Q e f U) {W : X → Prop} (w : mc_state Q e f W)
    (sub : ∀ a, cb_constructible Q e f o a → U a → W a) : ∀ x, U x → W x := by
  intro x ux
  refine (w.2.2 x).mpr ⟨mc_fixed u ux,?_⟩
  intro b wb
  have ub : lub_upper Q e f U b := (mc_lower_probes h s bd u).mp
    ⟨wb.1,fun a ha => wb.2 a (sub a ha.1 ha.2)⟩
  exact ub.2 x ux

theorem mc_lower (h : rf_law Q e o) (s : Start Q e f o) (bd : hr_bounded Q e f)
    (u : mc_state Q e f U) : ∃ a, cb_constructible Q e f o a ∧ U a := by
  have p := s.1.spine
  have g := Seed.moves p.incidence p.moves
  obtain ⟨x,ux⟩ := u.1
  have fx := mc_fixed u ux
  have fe := adjoint_unit p
  obtain ⟨y,ey⟩ := g.solve p.origin fe.1 fx.1
  have yx := hr_raise s (g.commute p.origin ey)
  obtain ⟨a,ca,_,ax⟩ := mc_dense h s bd (norm_fixed_gap p fe fx ey) fx yx
  exact ⟨a,ca,mc_down s u ux (lub_le s ax)⟩

theorem mc_above (s : Start Q e f o) (bd : hr_bounded Q e f) (u : mc_state Q e f U) :
    ∃ b, cb_constructible Q e f o b ∧ lub_upper Q e f U b := by
  obtain ⟨x,up⟩ := u.2.1
  obtain ⟨b,mb,xb⟩ := bd x up.1
  exact ⟨b,mc_mark s mb,mark_fixed s.1.spine mb,fun a ua =>
    norm_trans s.1.spine s.from_contact (up.2 a ua) xb⟩

#print axioms mc_lower_probes
#print axioms mc_upper_probes
#print axioms mc_compare
#print axioms mc_lower
#print axioms mc_above
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
