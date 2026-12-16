import ReturnMidEntry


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

variable {U V : X → X → Prop}
variable {S : X → Prop} {W : (X → X → Prop) → X → X → Prop}

/-- A factorization within the common motions, retaining a
    commuting witness so the construction can continue. -/
def ex_half (Q D T : X → X → Prop) :=
  ∃ C, sc_pair Q C C ∧ (∀ x y, Chain C D x y ↔ Chain D C x y) ∧
    ∀ x y, T x y ↔ Chain C C x y

theorem ex_advance (d : sc_pair Q D D) (h : ex_half Q D M) :
    ex_half Q D (Chain (Chain M D) D) := by
  obtain ⟨C,c,move,sq⟩ := h
  refine ⟨_,sc_join c d,?_,?_⟩
  · intro x y
    constructor
    · rintro ⟨a,h,ay⟩
      obtain ⟨b,xb,ba⟩ := (move _ _).mp h
      exact ⟨b,xb,a,ba,ay⟩
    rintro ⟨b,xb,a,ba,ay⟩
    exact ⟨a,(move _ _).mpr ⟨b,xb,ba⟩,ay⟩
  intro x y
  constructor
  · rintro ⟨a,⟨b,xb,ba⟩,ay⟩
    obtain ⟨k,xk,kb⟩ := (sq _ _).mp xb
    obtain ⟨t,kt,ta⟩ := (move _ _).mp ⟨b,kb,ba⟩
    exact ⟨t,⟨k,xk,kt⟩,a,ta,ay⟩
  rintro ⟨t,⟨k,xk,kt⟩,a,ta,ay⟩
  obtain ⟨b,kb,ba⟩ := (move _ _).mpr ⟨t,kt,ta⟩
  exact ⟨a,⟨b,(sq _ _).mpr ⟨k,xk,kb⟩,ba⟩,ay⟩

/-- Coupling the two iterations forces every common motion at the
    return stage to factor as two identical common steps. -/
theorem ex_parity (run : sc_run Q e S W) (ne : ¬ Origin Q e) (nf : ¬ Origin Q f)
    (ef : sx_quiet Q e f) (fe : sx_quiet Q f e) (off : ¬ S f) (d : sc_pair Q D D) :
    ex_half Q D (W D) := by
  have h := run (fun A B =>
    (A f ∧ ex_half Q D (Chain (B D) D)) ∨ (A e ∧ ex_half Q D (B D)))
    (.inl ⟨ef,D,d,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩) (by
      rintro A B (⟨af,h⟩|⟨ae,h⟩)
      · exact .inr ⟨⟨f,nf,af,fe⟩,h⟩
      exact .inl ⟨⟨e,ne,ae,ef⟩,ex_advance d h⟩)
  exact (h.resolve_left (fun v => off v.1)).2

theorem ex_halve (st : Start Q e f o) (run : sc_run Q e S W)
    (ret : ∀ x, S x → Aligned Q e x) (d : sc_pair Q D D) : ex_half Q D (W D) := by
  have ne := sx_mark (sx_env_of st)
  obtain ⟨sym,_,zero,step,_⟩ := sx_env_of st
  obtain ⟨t,nt,et⟩ := sx_live ne (sx_return_of st)
  obtain ⟨te,off⟩ := sx_reverse sym zero step et nt
  exact ex_parity run ne nt et te (fun ht => off (ret _ ht)) d

#print axioms ex_half
#print axioms ex_advance
#print axioms ex_parity
#print axioms ex_halve
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
