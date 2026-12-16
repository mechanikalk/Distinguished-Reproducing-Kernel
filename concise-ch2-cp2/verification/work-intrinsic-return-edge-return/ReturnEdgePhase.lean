import ReturnLocalRecord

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

/-- The transverse witness of the displacement gives a two-step
    return independently of any bounds on the fixed directions. -/
theorem er_back (g : lm_base Q e o) : sx_next Q (sx_quiet Q e) e := by
  obtain ⟨_,step⟩ := g.2.2.1
  have h := sx_graph g.1 g.2.1 (tr_live g.1 g.2.1 step)
  have rot := sc_orient h (sc_position h g.2.2.2.1)
  obtain ⟨f,u,_,ef,_,uf,_⟩ := step.2.2.1
  have nf : ¬ Origin Q f := fun z => z u (g.1 u f uf)
  exact ⟨f,nf,ef,(sc_transfer h).mpr
    (sc_reverse ((h.origin _).mp g.2.1) (lm_axes g) rot
      (fun z => nf ((h.origin _).mpr z)) ((sc_transfer h).mp ef))⟩

/-- Every run contains the entire first layer, or it contains the
    entire second layer and the iterated motion factors as a square.
    The same alternative applies to all paired motions. -/
theorem er_parity (g : lm_base Q e o) {S : X → Prop} {W : (X → X → Prop) → X → X → Prop}
    (run : sc_run Q e S W) :
    (∀ x, sx_quiet Q e x → S x) ∨
      ((∀ x, sx_next Q (sx_quiet Q e) x → S x) ∧
       ∀ M N, sc_pair Q M N → sc_factor Q M (W M)) := by
  obtain ⟨_,step⟩ := g.2.2.1
  have ne := tr_live g.1 g.2.1 step
  have h := run (fun A B =>
    ((∀ x, sx_quiet Q e x → A x) ∧ ∀ M N, sc_pair Q M N → sc_factor Q M (Chain (B M) M)) ∨
    ((∀ x, sx_next Q (sx_quiet Q e) x → A x) ∧ ∀ M N, sc_pair Q M N → sc_factor Q M (B M)))
    (.inl ⟨fun _ a => a,fun M N m => ⟨M,N,m,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩⟩)
    (by
      rintro A B (⟨one,sq⟩|⟨two,sq⟩)
      · refine .inr ⟨?_,sq⟩
        rintro x ⟨y,ny,ey,yx⟩
        exact ⟨y,ny,one y ey,yx⟩
      exact .inl ⟨fun x ex => ⟨e,ne,two e (er_back g),ex⟩,
        fun M N m => sc_extend m (sq M N m)⟩)
  exact h.imp And.left id

theorem er_even (g : lm_base Q e o) {S : X → Prop} {W : (X → X → Prop) → X → X → Prop}
    (run : sc_run Q e S W) (off : ∃ f, sx_quiet Q e f ∧ ¬ S f) :
    (∀ x, sx_next Q (sx_quiet Q e) x → S x) ∧
    ∀ M N, sc_pair Q M N → sc_factor Q M (W M) := by
  obtain ⟨f,ef,nf⟩ := off
  exact (er_parity g run).resolve_left (fun all => nf (all f ef))

#print axioms er_back
#print axioms er_parity
#print axioms er_even
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
