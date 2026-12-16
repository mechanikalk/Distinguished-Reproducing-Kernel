import ReturnHalfDistance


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



/-- Bisect by the strict comparison of the target with the cube of
    the midpoint. Equality keeps the midpoint as the left endpoint.
    This yields nested cubic brackets without a limit assumption. -/
theorem hr_bracket (h : rf_law Q e o) (s : Start Q e f o)
    (oa : NormBelow Q e f o a) (ae : NormLess Q e a e) :
    ∃ W, dy_path Q e o W ∧ ∀ n x y, W n x y → ∃ u b v c,
      Times Q e f x x u ∧ Times Q e f u x b ∧ Times Q e f y y v ∧ Times Q e f v y c ∧
      NormBelow Q e f b a ∧ NormLess Q e a c := by
  have p := s.1.spine
  have fa := norm_square_fixed p (lub_cone s oa)
  let P := fun m => ∃ u b, Times Q e f m m u ∧ Times Q e f u m b ∧ NormLess Q e a b
  have test (m) (fm : Adjoint Q e f m m) : P m ∨
      (¬ P m ∧ ∃ u b, Times Q e f m m u ∧ Times Q e f u m b ∧ NormBelow Q e f b a) := by
    obtain ⟨u,mm⟩ := p.product fm.1 fm.1
    obtain ⟨b,um⟩ := p.product (product_axis mm) fm.1
    have fb := (fm.product p fm mm mm).product p fm um (cx_ab s um)
    rcases lub_cases h s fa fb with ab|ba
    · exact .inl ⟨u,b,mm,um,ab⟩
    refine .inr ⟨?_,u,b,mm,um,ba⟩
    rintro ⟨_,_,sq,cube,lt⟩
    obtain rfl := p.incidence.rays.single sq mm
    obtain rfl := p.incidence.rays.single cube um
    exact lub_absurd s lt ba
  obtain ⟨W,path,move⟩ := dy_choose s (fun _ => P)
    (fun _ m fm => (test m fm).imp id And.left)
  refine ⟨W,path,?_⟩
  intro n x y xy
  induction n generalizing x y with
  | zero =>
    obtain ⟨_,_,_,only⟩ := path.2.1 0
    obtain ⟨rfl,rfl⟩ := only o e path.1
    obtain ⟨rfl,rfl⟩ := only x y xy
    have oo := p.times_zero_right (zero_axis p.origin)
    have ee := p.unit_right (adjoint_unit p).1
    exact ⟨_,_,_,_,oo,oo,ee,ee,oa,ae⟩
  | succ n ih =>
    obtain ⟨l,r,lr,_⟩ := path.2.1 n
    obtain ⟨u,b,v,c,ll,ul,rr,vr,ba,ac⟩ := ih l r lr
    obtain ⟨m,fm,_,_,side⟩ := move n l r x y lr xy
    rcases side with ⟨yes,rfl,rfl⟩|⟨no,rfl,rfl⟩
    · obtain ⟨_,_,mm,wm,ad⟩ := yes
      exact ⟨_,_,_,_,ll,ul,mm,wm,ba,ad⟩
    obtain ⟨_,_,mm,wm,da⟩ := ((test _ fm).resolve_left no).2
    exact ⟨_,_,_,_,mm,wm,rr,vr,da,ac⟩

#print axioms hr_bracket
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
