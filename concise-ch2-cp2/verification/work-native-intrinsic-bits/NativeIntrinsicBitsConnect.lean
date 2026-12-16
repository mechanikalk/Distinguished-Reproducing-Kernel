import NativeIntrinsicBitsAlgebra
import NativeIntrinsicBitsMarks

/-! Relate geometric operation graphs to the logical connectives on propositions represented by points. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times Corner Grid)
open PencilMoves (zero_axis)

variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i x y q s t u v a b r z w k n j l d : X}
variable {M N D T S : X → X → Prop}

variable {P R : Prop}

theorem StripTruth.at_zero (t : StripTruth Q e f o) (n : ¬ P) (z : X) :
    BitValue Q e f P z ↔ z=o :=
  ⟨fun h => t.unique h ((t.zero P).mpr n),fun eq => eq.symm ▸ (t.zero P).mpr n⟩

theorem StripTruth.at_one (t : StripTruth Q e f o) (u : P) (z : X) :
    BitValue Q e f P z ↔ z=e :=
  ⟨fun h => t.unique h ((t.one P).mpr u),fun eq => eq.symm ▸ (t.one P).mpr u⟩

theorem StripTruth.binary (t : StripTruth Q e f o) (p : BitValue Q e f P x)
    (q : BitValue Q e f R y) (z : X) :
    (StripBoth Q e f x y z ↔ BitValue Q e f (P ∧ R) z) ∧
    (StripEither Q e f x y z ↔ BitValue Q e f (P ∨ R) z) := by
  obtain ⟨oo,oe,eo,ee⟩ := t.2.2 z
  rcases (t.2.1 x).mp p.1 with hx|hx <;> subst x
  · have a := (t.zero P).mp p
    rcases (t.2.1 y).mp q.1 with hy|hy <;> subst y
    · have b := (t.zero R).mp q
      exact ⟨oo.1.trans (t.at_zero (P:=P ∧ R) (fun h => a h.1) z).symm,
        oo.2.trans (t.at_zero (P:=P ∨ R) (fun h => h.elim a b) z).symm⟩
    exact ⟨oe.1.trans (t.at_zero (P:=P ∧ R) (fun h => a h.1) z).symm,
      oe.2.trans (t.at_one (P:=P ∨ R) (.inr ((t.one R).mp q)) z).symm⟩
  have a := (t.one P).mp p
  rcases (t.2.1 y).mp q.1 with hy|hy <;> subst y
  · have b := (t.zero R).mp q
    exact ⟨eo.1.trans (t.at_zero (P:=P ∧ R) (fun h => b h.2) z).symm,
      eo.2.trans (t.at_one (P:=P ∨ R) (.inl a) z).symm⟩
  exact ⟨ee.1.trans (t.at_one (P:=P ∧ R) ⟨a,(t.one R).mp q⟩ z).symm,
    ee.2.trans (t.at_one (P:=P ∨ R) (.inl a) z).symm⟩

theorem StripTruth.negation (t : StripTruth Q e f o) (p : Spine Q e f o)
    (h : ShearArithmetic Q e f) (u : BitValue Q e f P x) (z : X) :
    StripComplement Q e f x z ↔ BitValue Q e f (¬ P) z := by
  have ops := Seed.moves p.incidence p.moves
  have sub {y : X} (k : Plus Q e f x y e) : StripComplement Q e f x z ↔ z=y :=
    ⟨fun g => ops.cancel p.origin ((h.minus e x z).mp g.2) k,
      fun eq => ⟨u.1,(h.minus e x z).mpr (eq.symm ▸ k)⟩⟩
  have eo := ops.plus_zero (show Radial Q e e from .inl rfl) p.origin
  rcases (t.2.1 x).mp u.1 with r|r <;> subst x
  · exact (sub (ops.commute p.origin eo)).trans (t.at_one ((t.zero P).mp u) z).symm
  exact (sub eo).trans (t.at_zero (P:=¬ P) (fun n => n ((t.one P).mp u)) z).symm

#print axioms StripTruth.at_zero
#print axioms StripTruth.at_one
#print axioms StripTruth.binary
#print axioms StripTruth.negation
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
