import ReturnEdgePhase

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
variable {E F O I J : Y} {U : X → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}
variable {V W Z P H J A₁ B₁ A₂ B₂ : X → Prop}
variable {α β γ δ ε ζ : (X → Prop) × (X → Prop)}

/-- The inclusion of the second layer in the reference direction
    gives both exact transitions. The converse inclusion uses the
    live transverse point and reciprocity of the silence relation. -/
theorem er_layers (g : lm_base Q e o)
    (h : ∀ z, sx_next Q (sx_quiet Q e) z → Aligned Q e z) (x : X) :
    (sx_next Q (sx_quiet Q e) x ↔ Aligned Q e x) ∧
    (sx_next Q (Aligned Q e) x ↔ sx_quiet Q e x) := by
  obtain ⟨_,step⟩ := g.2.2.1
  have ne := tr_live g.1 g.2.1 step
  have s := sx_graph g.1 g.2.1 ne
  have ho := (s.origin _).mp g.2.1
  have along {y : X} (ny : ¬ Origin Q y) (ey : Aligned Q e y) (k : X) :
      sx_quiet Q y k ↔ sx_quiet Q e k :=
    (sc_transfer s).trans ((ev_axis_quiet (lm_axes g) ho ((aligned_change s _ _).mp ey)
      (fun z => ny ((s.origin _).mpr z)) k).trans (sc_transfer s).symm)
  refine ⟨⟨h x,?_⟩,⟨?_,fun q => ⟨e,ne,⟨e,.inl rfl,fun _ => Iff.rfl⟩,q⟩⟩⟩
  · intro ex
    obtain ⟨f,nf,ef,_⟩ := er_back g
    refine ⟨f,nf,ef,?_⟩
    rcases lm_quiet_split g x with ox|nx
    · exact fun t _ => ox t
    have xf := (along nx ex f).mpr ef
    exact (sc_transfer s).mpr (sc_reverse ho (lm_axes g) (sc_orient s (sc_position s g.2.2.2.1))
      (fun z => nf ((s.origin _).mpr z)) ((sc_transfer s).mp xf))
  rintro ⟨y,ny,ey,yx⟩
  exact (along ny ey x).mp yx

/-- Every positive run ends in one of just two layers. -/
theorem er_alternate (g : lm_base Q e o)
    (h : ∀ z, sx_next Q (sx_quiet Q e) z → Aligned Q e z)
    {S : X → Prop} {W : (X → X → Prop) → X → X → Prop} (run : sc_run Q e S W) :
    (∀ z, S z ↔ sx_quiet Q e z) ∨ (∀ z, S z ↔ Aligned Q e z) := by
  apply sc_layer run (fun A => (∀ z, A z ↔ sx_quiet Q e z) ∨ (∀ z, A z ↔ Aligned Q e z))
    (.inl fun _ => Iff.rfl)
  rintro A (first|second)
  · exact .inr fun z => (exists_congr fun y => and_congr Iff.rfl
      (and_congr (first y) Iff.rfl)).trans (er_layers g h z).1
  exact .inl fun z => (exists_congr fun y => and_congr Iff.rfl
    (and_congr (second y) Iff.rfl)).trans (er_layers g h z).2

/-- One live axial endpoint forces square factorization for every
    paired motion in that run. -/
theorem er_square (g : lm_base Q e o)
    (h : ∀ z, sx_next Q (sx_quiet Q e) z → Aligned Q e z)
    {S : X → Prop} {W : (X → X → Prop) → X → X → Prop} (run : sc_run Q e S W)
    (sa : S a) (na : ¬ Origin Q a) (ea : Aligned Q e a) :
    ∀ M N, sc_pair Q M N → sc_factor Q M (W M) := by
  have endAt := (er_alternate g h run).resolve_left
    (fun first => lm_quiet_away g na ((first a).mp sa) ea)
  obtain ⟨f,nf,ef,_⟩ := er_back g
  exact (er_even g run ⟨f,ef,fun sf => lm_quiet_away g nf ef ((endAt f).mp sf)⟩).2

#print axioms er_layers
#print axioms er_alternate
#print axioms er_square
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
