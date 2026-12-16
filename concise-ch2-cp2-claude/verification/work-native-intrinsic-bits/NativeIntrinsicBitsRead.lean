import NativeIntrinsicBitsConnect

/-! Remove the chart arguments. The logical connectives on the right specify the meaning of operations defined on the left by geometric constructions. -/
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

def TableConjunction (K : X → X → X → Prop) (x y z : X) :=
  ∃ e f o, OrbitSource K e f o ∧ StripBoth (Links K) e f x y z

def TableDisjunction (K : X → X → X → Prop) (x y z : X) :=
  ∃ e f o, OrbitSource K e f o ∧ StripEither (Links K) e f x y z

def TableNegation (K : X → X → X → Prop) (x z : X) :=
  ∃ e f o, OrbitSource K e f o ∧ StripComplement (Links K) e f x z

def TableImplication (K : X → X → X → Prop) (x y z : X) :=
  ∃ u, TableNegation K x u ∧ TableDisjunction K u y z

theorem OrbitSource.readable (s : OrbitSource K e f o) (P : Prop) :
    (∃ x, ReadsBit K P x) ↔ P ∨ ¬ P :=
  (exists_congr (s.read_bit P)).trans (s.bits.readable P)

theorem OrbitSource.unique_bit (s : OrbitSource K e f o)
    (p : ReadsBit K P x) (q : ReadsBit K P y) : x=y :=
  s.bits.unique ((s.read_bit P x).mp p) ((s.read_bit P y).mp q)

theorem OrbitSource.read_binary (s : OrbitSource K e f o) (p : ReadsBit K P x)
    (q : ReadsBit K R y) (z : X) :
    (TableConjunction K x y z ↔ ReadsBit K (P ∧ R) z) ∧
    (TableDisjunction K x y z ↔ ReadsBit K (P ∨ R) z) := by
  have keep {a b c : X} (r : OrbitSource K a b c) :
      (StripBoth (Links K) a b x y z ↔ ReadsBit K (P ∧ R) z) ∧
      (StripEither (Links K) a b x y z ↔ ReadsBit K (P ∨ R) z) := by
    have t := r.bits.binary ((r.read_bit P x).mp p) ((r.read_bit R y).mp q) z
    exact ⟨t.1.trans (r.read_bit _ z).symm,t.2.trans (r.read_bit _ z).symm⟩
  exact ⟨⟨fun ⟨_,_,_,r,m⟩ => (keep r).1.mp m,fun h => ⟨_,_,_,s,(keep s).1.mpr h⟩⟩,
    ⟨fun ⟨_,_,_,r,m⟩ => (keep r).2.mp m,fun h => ⟨_,_,_,s,(keep s).2.mpr h⟩⟩⟩

theorem OrbitSource.read_negation (s : OrbitSource K e f o) (p : ReadsBit K P x) (z : X) :
    TableNegation K x z ↔ ReadsBit K (¬ P) z := by
  have keep {a b c : X} (r : OrbitSource K a b c) :
      StripComplement (Links K) a b x z ↔ ReadsBit K (¬ P) z :=
    (r.bits.negation r.site.2.2 r.chart_operations.1 ((r.read_bit P x).mp p) z).trans
      (r.read_bit _ z).symm
  exact ⟨fun ⟨_,_,_,r,m⟩ => (keep r).mp m,fun h => ⟨_,_,_,s,(keep s).mpr h⟩⟩

theorem ReadsBit.convert (p : ReadsBit K P x) (h : P ↔ R) : ReadsBit K R x :=
  ⟨p.1,h.symm.trans p.2⟩

theorem OrbitSource.read_implication (s : OrbitSource K e f o) (p : ReadsBit K P x)
    (q : ReadsBit K R y) (z : X) : TableImplication K x y z ↔ ReadsBit K (P → R) z := by
  constructor
  · rintro ⟨u,n,l⟩
    have m := (s.read_binary ((s.read_negation p u).mp n) q z).2.mp l
    exact m.convert ⟨fun v a => v.elim (fun h => (h a).elim) id,
      fun g => ((s.readable P).mp ⟨x,p⟩).elim (fun a => .inr (g a)) Or.inl⟩
  intro h
  have v := (s.readable P).mp ⟨x,p⟩
  obtain ⟨u,n⟩ := (s.readable (¬ P)).mpr (v.elim (fun a => .inr (fun b => b a)) Or.inl)
  exact ⟨u,(s.read_negation p u).mpr n,(s.read_binary n q z).2.mpr
    (h.convert ⟨fun g => v.elim (fun a => .inr (g a)) Or.inl,
      fun k a => k.elim (fun b => (b a).elim) id⟩)⟩

#print axioms TableConjunction
#print axioms TableDisjunction
#print axioms TableNegation
#print axioms TableImplication
#print axioms OrbitSource.readable
#print axioms OrbitSource.unique_bit
#print axioms OrbitSource.read_binary
#print axioms OrbitSource.read_negation
#print axioms ReadsBit.convert
#print axioms OrbitSource.read_implication
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
