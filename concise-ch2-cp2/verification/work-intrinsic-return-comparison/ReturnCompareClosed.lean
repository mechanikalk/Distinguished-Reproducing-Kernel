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

/-- The all-subsets variant recovers the full least-upper-bound property
    of the self-adjoint line, including arbitrary undecided subsets. -/
theorem rv_closed_iff (h : rf_law (Links K) e o) (s : Start (Links K) e f o)
    (r : ReturnsAt K e f o) : rv_closed K ↔ lub_complete (Links K) e f := by
  have p := s.1.spine
  constructor
  · intro c
    apply (lub_interval_iff h s).mpr
    rintro A bounds ⟨t,ht⟩
    let U := fun x => ∃ u, A u ∧ Projective.pairing (Links K) e x x u
    have rep {x b : X} (xx : Projective.pairing (Links K) e x x b) :
        rv_top K U x ↔ lub_upper (Links K) e f A b := by
      constructor
      · intro top
        refine ⟨rv_fixed s xx,?_⟩
        intro u hu
        obtain ⟨y,yy⟩ := rv_realize s (bounds u hu).2.1
        exact (rv_le r yy xx).mp (top y ⟨u,hu,yy⟩)
      rintro up y ⟨u,hu,yy⟩
      exact (rv_le r yy xx).mpr (up.2 u hu)
    have fe := adjoint_unit p
    have ee := line_pair p fe.1 fe (p.unit_right fe.1)
    apply (rv_sup s r (A:=A) ⟨t,ht,(bounds t ht).2.1⟩ rep).mp
    exact c U ⟨e,(rep ee).mpr ⟨fe,fun u hu => lub_le s (bounds u hu).2.2⟩⟩
  rintro c U ⟨x,top⟩
  let A := fun t => t = o ∨ ∃ y, U y ∧ Projective.pairing (Links K) e y y t
  have fixed : ∀ t, A t → Adjoint (Links K) e f t t := by
    rintro _ (rfl|⟨_,_,yy⟩)
    · exact adjoint_zero p
    exact rv_fixed s yy
  have rep {z b : X} (zz : Projective.pairing (Links K) e z z b) :
      rv_top K U z ↔ lub_upper (Links K) e f A b := by
    constructor
    · intro up
      refine ⟨rv_fixed s zz,?_⟩
      rintro _ (rfl|⟨y,hy,yy⟩)
      · exact rv_nonneg s zz
      exact (rv_le r yy zz).mp (up y hy)
    intro up y hy
    obtain ⟨t,_,yy,_⟩ := pair_value p y y
    exact (rv_le r yy zz).mpr (up.2 t (.inr ⟨y,hy,yy⟩))
  obtain ⟨b,_,xx,_⟩ := pair_value p x x
  have ho : A o := .inl rfl
  apply (rv_sup s r (A:=A) ⟨o,ho,norm_refl p (adjoint_zero p).1⟩ rep).mpr
  exact c A fixed ⟨o,ho⟩ ⟨b,(rep xx).mp top⟩

#print axioms rv_closed_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
