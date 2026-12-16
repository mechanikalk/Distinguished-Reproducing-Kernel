import ReturnHalfDouble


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

/-- The family of all [0,1/i] for unit marks i at least one.
    It is nested, contains [0,1], and contains the lower half of
    every member. Each interval supplies its own denominator. -/
theorem hr_zero_chain (h : rf_law Q e o) (s : Start Q e f o) :
    ∃ D, dy_chain Q e o D ∧ dy_common Q e D o ∧
      ∀ a b, D a b → a=o ∧ NormLess Q e o b ∧
        ∃ i, Projective.Mark Q e i ∧ Times Q e f b i e := by
  have p := s.1.spine
  have g := Seed.moves p.incidence p.moves
  have test := norm_test p s.from_contact
  have oe := lub_unit_positive s
  have ee := norm_refl p (adjoint_unit p).1
  have ee' := p.unit_left (adjoint_unit p).1
  have oo := (test _ _).mpr (norm_refl p (adjoint_zero p).1)
  let D := fun a b => a=o ∧ NormLess Q e o b ∧
    ∃ i, Projective.Mark Q e i ∧ NormBelow Q e f e i ∧ Times Q e f b i e
  refine ⟨D,⟨⟨rfl,oe,e,hr_unit s,ee,ee'⟩,?_,?_,?_⟩,?_,?_⟩
  · rintro a b ⟨eq,ob,i,_,ei,bi⟩
    subst a
    exact ⟨oo,ob.1,(test _ _).mpr ((lub_inv_le s ob oe bi ee').mpr ei)⟩
  · rintro a b u v ⟨eq,ob,_⟩ ⟨eq',ov,_⟩
    subst a u
    rcases lub_total h s (norm_square_fixed p (lub_cone s (lub_le s ov)))
        (norm_square_fixed p (lub_cone s (lub_le s ob))) with vb|bv
    · exact .inl ⟨oo,(test _ _).mpr vb⟩
    exact .inr ⟨oo,(test _ _).mpr bv⟩
  · rintro a b ⟨eq,ob,i,mi,ei,bi⟩
    subst a
    have fb := norm_square_fixed p (lub_cone s (lub_le s ob))
    obtain ⟨m,mid,_,om,_,_⟩ := dy_middle s (adjoint_zero p) fb ob
    have child : dy_step Q e o b o m := ⟨m,mid,.inl ⟨rfl,rfl⟩⟩
    obtain ⟨d,od,dd⟩ := hr_half s child (g.commute p.origin (g.plus_zero fb.1 p.origin))
    have rd := ((p.incidence.projective_plus p.moves _ _ _).mpr od).2.1
    have eq := g.single p.origin (g.plus_zero rd p.origin) (g.commute p.origin od)
    subst d
    obtain ⟨j,mj,ii,mj'⟩ := hr_double s dd mi bi
    have oi := norm_trans p s.from_contact (lub_le s oe) ei
    have ej := (lim_plus s (adjoint_zero p) (mark_fixed p mi)
      (g.commute p.origin (g.plus_zero (adjoint_unit p).1 p.origin)) ii oi).1 ei
    exact ⟨o,m,⟨rfl,om,j,mj,ej,mj'⟩,child⟩
  · rintro a b ⟨eq,ob,_⟩
    subst a
    exact ⟨oo,ob.1⟩
  rintro a b ⟨eq,ob,i,mi,_,bi⟩
  exact ⟨eq,ob,i,mi,bi⟩

#print axioms hr_zero_chain
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
