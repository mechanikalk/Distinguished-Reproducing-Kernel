import NativeStepLimitPairs

/-! Common convergence on sparse adjacent samples upgrades to full
convergence. First separate putative limits by a shared conjugate.
Then interlace a converging extraction with late violations of a
tolerance. Each adjacent sample sees one index of each kind. -/
set_option genInjectivity false
set_option maxHeartbeats 2400000
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (Conjugate Plus Origin)
open NativeCauchyScalars (sequenceStar sequenceConstant)
variable {X : Type} {Q : X → X → Prop} {e f i x y : X} {a : Nat → X}

theorem Rapid.advance (ha : Rapid Q e f i a) (φ : Nat → Nat) (hφ : ∀ n, n≤φ n) :
    Rapid Q e f i (fun n => a (φ n)) := by
  obtain ⟨c,hc,hd⟩ := ha
  exact ⟨fun n => c (φ n),fun _ => hc _,fun k r s hr hs =>
    hd _ _ _ (Nat.le_trans hr (hφ _)) (Nat.le_trans hs (hφ _))⟩

namespace ClusterTests
variable (h : ClusterTests Q e f i) (c : CodeAgreement Q e f)
include h c

theorem adjacent (ha : Rapid Q e f i a) :
    ∃ (φ : Nat → Nat) (x : X), (∀ n, n≤φ n) ∧
      Tends Q e f i (fun n => a (φ n)) x ∧ Tends Q e f i (fun n => a (φ n).succ) x := by
  obtain ⟨φ,z,hφ,hz⟩ := h.thin ((c.rapid_agreement _ _).mpr ha)
  refine ⟨φ,z,fun n => (c.le _ _).mp (hφ n),
    (c.tends _ _ _).mp ?_,(c.tends _ _ _).mp ?_⟩
  · intro q hq
    obtain ⟨m,hm⟩ := hz q hq
    exact ⟨m,fun n hn => (hm n hn).1⟩
  · intro q hq
    obtain ⟨m,hm⟩ := hz q hq
    exact ⟨m,fun n hn => (hm n hn).2⟩

/-- A common conjugate can be obtained using only a subsequence of
the sequence of conjugates. The original convergence is preserved by
the same reindexing. -/
theorem unique (p : LeanPencils Q e f) (d : LeanDrawings Q e f i)
    (ha : Rapid Q e f i a) (hx : Tends Q e f i a x) (hy : Tends Q e f i a y) : x=y := by
  obtain ⟨b,hb⟩ := drawings_iff.mp ha.drawings
  let v n := Classical.choose (d.conjugate (hb n))
  have hv : Stream Q e f i (sequenceStar b) v :=
    fun n => (Classical.choose_spec (d.conjugate (hb n))).1
  have hs n : Conjugate Q e f (a n) (v n) := (Classical.choose_spec (d.conjugate (hb n))).2
  obtain ⟨φ,hφ,hv'⟩ := (drawings_iff.mpr ⟨_,hv⟩).rapid_subsequence
  obtain ⟨ψ,z,hψ,hz,_⟩ := h.adjacent c hv'
  let χ n := φ (ψ n)
  have hχ n : n≤χ n := Nat.le_trans (hψ n) (hφ _)
  have partner (r : X) (hr : Tends Q e f i a r) : Conjugate Q e f r z :=
    h.conjugate ((c.arrival_agreement _ _ _).mpr ⟨ha.advance χ hχ,hr.skip χ hχ⟩)
      ((c.arrival_agreement _ _ _).mpr ⟨hv'.advance ψ hψ,hz⟩) (fun _ => hs _)
  obtain ⟨o,ho⟩ := d.origin
  have atZero : DrawsTo Q e f i (fun _ => o) o :=
    drawsTo_iff.mpr ⟨sequenceConstant 0,fun _ => Written.zero ho,stationary _⟩
  have add (n : Nat) : Plus Q e f (a n) o (a n) := by
    obtain ⟨_,_,w,t,hw,ht,_⟩ := d.sum _ _ (hb n).drawn ⟨.zero,ho⟩
    obtain rfl := p.strip _ _ w ho hw
    exact ⟨hw.1,_,_,hw,ht,fun _ _ => Iff.rfl⟩
  have ax : DrawsTo Q e f i a x := ⟨ha.drawings,hx⟩
  obtain ⟨_,_,hg,_⟩ :=
    (RapidGraph.preserved ((c.graph_agreement _ _).mp h.plus) ax atZero ax add).2
  exact p.strip_eq (p.same_star (partner _ hy) (partner _ hx)) (partner _ hy).1 ho hg

/-- A tolerance violated arbitrarily late yields an interlaced rapid
sequence. Every retained pair contains a violation and a good index.
The latter identify the extracted limit, contradicting the former. -/
theorem finish (p : LeanPencils Q e f) (d : LeanDrawings Q e f i)
    (ha : Rapid Q e f i a) : ∃ x, Tends Q e f i a x := by
  obtain ⟨φ,x,hφ,hx,_⟩ := h.adjacent c ha
  refine ⟨x,fun q hq => ?_⟩
  apply Classical.byContradiction
  intro hn
  let good n := a n=x ∨ Within Q e f i (a n) x q
  have bad (m : Nat) : ∃ n, m≤n ∧ ¬good n := by
    apply Classical.byContradiction
    intro hc
    exact hn ⟨m,fun n hmn => Classical.byContradiction fun hg => hc ⟨n,hmn,hg⟩⟩
  let b n := Classical.choose (bad n)
  have hb n : n≤b n ∧ ¬good (b n) := Classical.choose_spec (bad n)
  let ψ n := if n%2=0 then φ n else b n
  have hψ : ∀ n, n≤ψ n := by
    intro n
    unfold ψ
    split
    · exact hφ _
    · exact (hb n).1
  obtain ⟨σ,z,hσ,hl,hr⟩ := h.adjacent c (ha.advance ψ hψ)
  let χ n := if σ n%2=0 then σ n else (σ n).succ
  have hχ (n) : n≤χ n := by have := hσ n; unfold χ; split <;> omega
  have edge (n) : ψ (χ n)=φ (χ n) := by
    have even : χ n%2=0 := by unfold χ; split <;> omega
    exact if_pos even
  have agree : Tends Q e f i (fun n => a (φ (χ n))) z := by
    intro r hpos
    obtain ⟨l,gl⟩ := hl r hpos
    obtain ⟨k,gk⟩ := hr r hpos
    refine ⟨max l k,fun n hn' => ?_⟩
    dsimp only
    rw [← edge n]
    unfold χ
    split
    · exact gl n (Nat.le_trans (Nat.le_max_left _ _) hn')
    · exact gk n (Nat.le_trans (Nat.le_max_right _ _) hn')
  have eq := h.unique c p d ((ha.advance φ hφ).advance χ hχ) (hx.skip χ hχ) agree
  subst z
  obtain ⟨l,gl⟩ := hl q hq
  obtain ⟨k,gk⟩ := hr q hq
  let m := max l k
  by_cases he : σ m%2=0
  · have hg : good (ψ (σ m).succ) := gk m (Nat.le_max_right _ _)
    rw [show ψ (σ m).succ=b (σ m).succ from if_neg (by omega)] at hg
    exact (hb _).2 hg
  · have hg : good (ψ (σ m)) := gl m (Nat.le_max_left _ _)
    rw [show ψ (σ m)=b (σ m) from if_neg he] at hg
    exact (hb _).2 hg

omit c in
theorem tests (p : LeanPencils Q e f) (d : LeanDrawings Q e f i) (u : UnitSteps Q e f) :
    PointTests Q e f i := by
  have codes := (h.integers p d u).code_arithmetic
  refine ⟨?_,h.plus,h.times,h.conjugate,h.hit⟩
  intro a ha
  obtain ⟨x,hx⟩ := h.finish codes p d ((codes.rapid_agreement _ _).mp ha)
  exact ⟨x,(codes.tends _ _ _).mpr hx⟩

end ClusterTests

theorem cluster_ground_iff : PointGround Q e f i ↔ ¬ Box Q ∧ LeanPencils Q e f ∧
    LeanDrawings Q e f i ∧ UnitSteps Q e f ∧ ClusterTests Q e f i := by
  constructor
  · intro h
    exact ⟨h.noBox,h.grid,h.finite,h.units,h.clusters⟩
  · rintro ⟨b,p,d,u,h⟩
    exact ⟨b,p,d,u,h.tests p d u⟩

#print axioms Rapid.advance
#print axioms ClusterTests.adjacent
#print axioms ClusterTests.unique
#print axioms ClusterTests.finish
#print axioms ClusterTests.tests
#print axioms cluster_ground_iff
end Concise.NativeIncidenceDiagram
