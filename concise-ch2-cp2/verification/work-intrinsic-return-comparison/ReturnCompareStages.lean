import ReturnCompareSup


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

/-- At stage n retain every point whose squared radius has occurred
    through index n. The latest reading realizes a greatest radius,
    and strict increase supplies a point beyond every earlier one.
    Common upper comparisons therefore recover exactly the upper
    bounds of the original sequence. -/
theorem rv_expand (s : Start (Links K) e f o) (r : ReturnsAt K e f o)
    {A : Nat → X → Prop} (seq : lim_sequence A)
    (reads : ∀ n z, A n z → ∃ x, Projective.quadrance (Links K) e true o x z)
    (step : ∀ n z w, A n z → A (n+1) w → NormLess (Links K) e z w) :
    ∃ S : Nat → X → Prop, rv_stages K S ∧ rv_top K (fun y => ∃ n, S n y) e ∧
      (∀ {x b}, Projective.pairing (Links K) e x x b →
        (rv_top K (fun y => ∃ n, S n y) x ↔ lub_upper (Links K) e f (fun t => ∃ n, A n t) b)) ∧
      ∀ n t, A n t → ∃ x, S n x ∧ Projective.pairing (Links K) e x x t := by
  have p := s.1.spine
  have rad (n : Nat) (t : X) (atn : A n t) := (lub_radial s).mp (reads n t atn)
  have mono {i j : Nat} {x y : X} (le : i ≤ j) (ix : A i x) (jy : A j y) :
      NormBelow (Links K) e f x y :=
    lim_scale_mono s seq (fun n t u => (rad n t u).1)
      (fun n t u nt nu => lub_le s (step n t u nt nu)) le ix jy
  let S := fun n x => ∃ j t, j ≤ n ∧ A j t ∧ Projective.pairing (Links K) e x x t
  have stages : rv_stages K S := by
    refine ⟨?_,?_,?_⟩
    · intro n
      obtain ⟨t,nt,_⟩ := seq n
      obtain ⟨x,xx⟩ := rv_realize s (rad n t nt).2.1
      refine ⟨x,⟨n,t,Nat.le_refl n,nt,xx⟩,?_⟩
      rintro y ⟨j,u,le,ju,yy⟩
      exact (rv_le r yy xx).mpr (mono le ju nt)
    · rintro n x ⟨j,t,le,jt,xx⟩
      exact ⟨j,t,Nat.le.step le,jt,xx⟩
    intro n
    obtain ⟨t,nt,_⟩ := seq n
    obtain ⟨u,nu,_⟩ := seq (n+1)
    obtain ⟨x,xx⟩ := rv_realize s (rad (n+1) u nu).2.1
    refine ⟨x,⟨n+1,u,Nat.le_refl _,nu,xx⟩,?_⟩
    rintro y ⟨j,v,le,jv,yy⟩ xy
    exact lub_absurd s (step n t u nt nu)
      (norm_trans p s.from_contact ((rv_le r xx yy).mp xy) (mono le jv nt))
  have rep {x b : X} (xx : Projective.pairing (Links K) e x x b) :
      rv_top K (fun y => ∃ n, S n y) x ↔ lub_upper (Links K) e f (fun t => ∃ n, A n t) b := by
    constructor
    · intro top
      refine ⟨rv_fixed s xx,?_⟩
      rintro t ⟨n,nt⟩
      obtain ⟨y,yy⟩ := rv_realize s (rad n t nt).2.1
      exact (rv_le r yy xx).mp (top y ⟨n,n,t,Nat.le_refl n,nt,yy⟩)
    rintro bound y ⟨_,j,t,_,jt,yy⟩
    exact (rv_le r yy xx).mpr (bound.2 t ⟨j,jt⟩)
  have fe := adjoint_unit p
  have ee := line_pair p fe.1 fe (p.unit_right fe.1)
  refine ⟨S,stages,(rep ee).mpr ⟨fe,?_⟩,rep,?_⟩
  · rintro z ⟨n,nz⟩
    exact lub_le s (rad n z nz).2.2
  intro n t nt
  obtain ⟨x,xx⟩ := rv_realize s (rad n t nt).2.1
  exact ⟨x,⟨n,t,Nat.le_refl n,nt,xx⟩,xx⟩

theorem rv_to_strict (s : Start (Links K) e f o) (r : ReturnsAt K e f o)
    (num : rv_numbered K) : lim_strict (Links K) e f o := by
  intro A seq reads step
  obtain ⟨S,stages,top,rep,_⟩ := rv_expand s r seq reads step
  obtain ⟨t,at0,_⟩ := seq 0
  have pop : ∃ u, (∃ n, A n u) ∧ NormBelow (Links K) e f o u :=
    ⟨t,⟨0,at0⟩,((lub_radial s).mp (reads 0 t at0)).2.1⟩
  exact (rv_sup s r pop rep).mp (num S stages ⟨e,top⟩)

#print axioms rv_expand
#print axioms rv_to_strict
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
