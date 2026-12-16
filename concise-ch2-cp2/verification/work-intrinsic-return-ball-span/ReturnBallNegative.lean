import ReturnBallRange
import ReturnBallBranches
import ReturnBallRotation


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



/-- For a nonnegative cube root, crossing the unit is equivalent to its
    cube crossing the unit. -/
theorem bs_neg_unit (h : rf_law Q e o) (s : Start Q e f o) (ob : NormBelow Q e f o b)
    (bw : Cube Q e b w) : NormLess Q e e b ↔ NormLess Q e e w := by
  have p := s.1.spine
  have mul := p.incidence.projective_times p.moves
  obtain ⟨a,sq,cu⟩ := bw
  have bb := (mul _ _ _).mp sq
  have ab := (mul _ _ _).mp cu
  have fe := adjoint_unit p
  have ee := p.unit_right fe.1
  have ow := mc_root_nonneg s ob bb ab
  have le := mc_root_order h s ob (lub_le s (lub_unit_positive s)) bb ab ee ee
  constructor
  · intro eb
    rcases lub_cases h s fe (mc_right s (adjoint_zero p) ow) with ew|we
    · exact ew
    exact False.elim (lub_absurd s eb (le.mp we))
  intro ew
  rcases lub_cases h s fe (mc_right s (adjoint_zero p) ob) with eb|be
  · exact eb
  exact False.elim (lub_absurd s ew (le.mpr be))

/-- A nonpositive self-adjoint output is realized on the open ball
    exactly when its magnitude is a cube strictly greater than one. -/
theorem bs_negative (h : rf_law Q e o) (s : Start Q e f o) (obs : rf_observe Q e K L)
    (ow : NormBelow Q e f o w) (neg : Plus Q e f d w o) :
    bs_open Q L d ↔ NormLess Q e e w ∧ (∃ t, Cube Q e t w) := by
  have p := s.1.spine
  have g := Seed.moves p.incidence p.moves
  have mul := p.incidence.projective_times p.moves
  have hit := (bs_range h s obs d).2
  constructor
  · intro cell
    obtain ⟨t,half,td⟩ := hit.mp cell
    have rd := ((p.incidence.projective_plus p.moves _ _ _).mpr neg).1
    have nonpos := (norm_add_iff p (g.plus_zero rd p.origin) neg).mpr ow
    have fd := mc_left s (adjoint_zero p) nonpos
    rcases bs_real_branches h s td fd half with ⟨_,ot⟩|⟨b,v,eb,bv,dv⟩
    · obtain ⟨_,sq,cu⟩ := td
      have ro := (adjoint_zero p).1
      have oo := p.times_zero_right ro
      have le := mc_root_order h s (lub_le s ot) (norm_refl p ro)
        ((mul _ _ _).mp sq) ((mul _ _ _).mp cu) oo oo
      exact False.elim (lub_absurd s ot (le.mp nonpos))
    have vw := g.cancel p.origin dv neg
    subst v
    have ob := norm_trans p s.from_contact (lub_le s (lub_unit_positive s)) (lub_le s eb)
    exact ⟨(bs_neg_unit h s ob bv).mp eb,b,bv⟩
  rintro ⟨ew,t,a,sq,cu⟩
  obtain ⟨b,k,ob,bb,kb⟩ := mc_abs_cube h s (lub_cone s ow) ((mul _ _ _).mp sq) ((mul _ _ _).mp cu)
  have bw : Cube Q e b w := ⟨k,(mul _ _ _).mpr bb,(mul _ _ _).mpr kb⟩
  exact hit.mpr (bs_rotate h s ((bs_neg_unit h s ob bw).mpr ew) bw neg)

#print axioms bs_neg_unit
#print axioms bs_negative
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
