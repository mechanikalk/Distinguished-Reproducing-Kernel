import SymmetryCoreBase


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

variable {S : X → Prop} {W : (X → X → Prop) → (X → X → Prop)}

/-- One iteration advances all reachable directions and all
    candidate motions together. The common positive length is
    expressed by closure. There is no time or scalar parameter. -/
def sc_run (Q : (X → X → Prop)) (e : X) (S : X → Prop) (W : (X → X → Prop) → (X → X → Prop)) :=
  ∀ P : (X → Prop) → ((X → X → Prop) → (X → X → Prop)) → Prop, P (sx_quiet Q e) (fun M => M) →
    (∀ A B, P A B → P (sx_next Q A) (fun M => Chain (B M) M)) → P S W

/-- Reproduce all radial targets using the same iterate, with
    the same outcome under every incidence frame. -/
def sc_read (Q : (X → X → Prop)) (e o : X) (W : (X → X → Prop) → (X → X → Prop)) :=
  ∀ a, Radial Q e a → a=o ∨ ∃ M N, sc_pair Q M N ∧
    ∀ U V, sc_pair Q U V → ∀ b,
      U a b ↔ ∃ t v, U e t ∧ W M t v ∧ SameRow Q v b

def sc_cycle (Q : (X → X → Prop)) (e o : X) :=
  ∃ S W, sc_run Q e S W ∧ S e ∧ (∀ x, S x → Aligned Q e x) ∧ sc_read Q e o W

theorem sc_layer (run : sc_run Q e S W) : sx_layer Q e S :=
  fun P first step => run (fun A _ => P A) first (fun A _ => step A)

theorem sc_join {U V : (X → X → Prop)} (m : sc_pair Q M N) (n : sc_pair Q U V) :
    sc_pair Q (Chain M U) (Chain N V) := by
  have move {C D : (X → X → Prop)} (c : LineMotion Q C) (d : LineMotion Q D) :
      LineMotion Q (Chain C D) := by
    refine ⟨?_,?_,fun ⟨_,l,r⟩ k => (c.2.2 l k).trans (d.2.2 r k)⟩
    · intro x
      obtain ⟨y,l⟩ := c.1 x
      obtain ⟨z,r⟩ := d.1 y
      exact ⟨z,y,l,r⟩
    intro z
    obtain ⟨y,r⟩ := d.2.1 z
    obtain ⟨x,l⟩ := c.2.1 y
    exact ⟨x,y,l,r⟩
  exact ⟨move m.1 n.1,move m.2.1 n.2.1,
    fun ⟨_,l,r⟩ ⟨_,a,b⟩ => (m.2.2 l a).trans (n.2.2 r b)⟩

theorem sc_pair_run (run : sc_run Q e S W) (m : sc_pair Q M N) :
    sc_pair Q (W M) (W N) :=
  run (fun _ B => sc_pair Q (B M) (B N)) m fun _ _ h => sc_join h m

/-- The identity frame pins every radial target before we
    know whether the return has odd or even length. -/
theorem sc_run_axis (sym : ∀ x y, Q x y → Q y x)
    (s : Equivalent Q (Links (sx_edges Q e o))) (zero : Origin Q o) (ne : ¬ Origin Q e)
    (run : sc_run Q e S W) (read : sc_read Q e o W) : AxisOrbit (sx_edges Q e o) e o := by
  apply rl_axes_from _ ((s.origin o).mp zero) (fun z => ne ((s.origin e).mpr z))
  intro a ra
  rcases read a ((s.radial _ _).mpr ra) with eq|⟨M,N,m,g⟩
  · exact .inl eq
  have atId := g _ _ (sc_refl Q)
  have d := sc_pair_run run m
  obtain ⟨b,eb⟩ := d.1.1 e
  have eq : a=b := (atId b).mpr ⟨e,b,rfl,eb,fun _ => Iff.rfl⟩
  subst b
  refine .inr ⟨⟨_,_,sc_link sym s d,eb⟩,?_⟩
  intro b row
  exact ((atId b).mpr ⟨e,a,rfl,eb,fun t => (s _ _).trans ((row t).trans (s _ _).symm)⟩).symm

#print axioms sc_run
#print axioms sc_read
#print axioms sc_cycle
#print axioms sc_layer
#print axioms sc_join
#print axioms sc_pair_run
#print axioms sc_run_axis
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
