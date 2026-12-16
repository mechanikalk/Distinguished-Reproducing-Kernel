namespace Concise.Screen
open LogicalStrength Tagged HelperLogic
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Joint
universe u v w
variable {X : Type} {K : X → X → X → Prop} {e f o : X}


/-- Assign each proposition at least one mark. True statements must hit
    the unit, and a statement and its negation must hit opposite bits. -/
def assigns (K : X → X → X → Prop) (A : Prop → X → Prop) :=
  (∀ P : Prop, ∃ x, A P x) ∧
  (∀ P x, A P x → AtBit K x) ∧
  (∀ P x, A P x → P → AtUnit K x) ∧
  (∀ P x y, A P x → A (¬P) y → TableNegation K x y)

theorem forced (s : OrbitSource K e f o) {A : Prop → X → Prop} (h : assigns K A)
    {P : Prop} {x : X} (v : A P x) : ReadsBit K (¬¬P) x := by
  have a := bit_self (h.2.1 P x v)
  obtain ⟨y,b⟩ := h.1 (¬P)
  have neg := (s.read_negation a y).mp (h.2.2.2 P x y v b)
  refine ⟨a.1,?_,fun u np => neg.2.mpr (h.2.2.1 _ _ b np) u⟩
  intro nn
  exact ((s.readable _).mp ⟨x,a⟩).resolve_right (fun no => nn (fun p => no (h.2.2.1 _ _ v p)))

theorem normalized (s : OrbitSource K e f o) (A : Prop → X → Prop) :
    assigns K A ↔ weakExcluded ∧ ∀ P x, A P x ↔ ReadsBit K (¬¬P) x := by
  constructor
  · intro h
    constructor
    · intro P
      obtain ⟨x,a⟩ := h.1 P
      rcases (s.readable _).mp ⟨x,forced s h a⟩ with nn|nnn
      · exact .inr nn
      exact .inl (fun p => nnn (fun no => no p))
    intro P x
    refine ⟨forced s h,fun r => ?_⟩
    obtain ⟨y,b⟩ := h.1 P
    exact (s.unique_bit (forced s h b) r) ▸ b
  rintro ⟨weak,eq⟩
  refine ⟨?_,fun P x a => ((eq P x).mp a).1,
    fun P x a p => ((eq P x).mp a).2.mp (fun no => no p),?_⟩
  · intro P
    obtain ⟨x,r,_⟩ := double_bit s weak P
    exact ⟨x,(eq P x).mpr r⟩
  intro P x y a b
  exact (s.read_negation ((eq P x).mp a) y).mpr ((eq _ _).mp b)

theorem existence (s : OrbitSource K e f o) :
    (∃ A, assigns K A) ↔ negativeCoverage K := by
  apply Iff.trans _ (negative_exact s).symm
  exact ⟨fun ⟨A,h⟩ => ((normalized s A).mp h).1,
    fun weak => ⟨fun P => ReadsBit K (¬¬P),(normalized s _).mpr ⟨weak,fun _ _ => Iff.rfl⟩⟩⟩

/-- Even without a total assignment, the implication from a shared
    double-negated bit to equality already forces separation. -/
theorem same_bit (w : WholeComparison K) :
    separates K ↔ ∀ P Q x, ReadsBit K (¬¬P) x → ReadsBit K (¬¬Q) x → P=Q := by
  obtain ⟨e,f,o,test,prod⟩ := w.trial
  have s := (w.returns test prod).source
  constructor
  · intro sep P Q x a b
    have t := a.2.trans b.2.symm
    exact sep P Q (fun n m d => (silence s _ _).mpr
      ⟨fun np q => t.mpr (fun nq => nq q) np,fun nq p => t.mp (fun np => np p) nq⟩
      ((observed_depth w n m _ _).mp d))
  intro eq P Q none
  have em (R : Prop) : R ∨ ¬R := by
    have u : (R ∨ ¬R)=True := eq _ _ e
      ((s.read_bit _ _).mpr ((s.bits.one _).mpr
        (fun no => no (.inr (fun p => no (.inl p))))))
      ((s.read_bit _ _).mpr ((s.bits.one _).mpr (fun no => no True.intro)))
    exact Eq.mpr u True.intro
  have h := (silence s P Q).mp (none 0 0)
  obtain ⟨x,a,_⟩ := double_bit s (fun R => em (¬R)) P
  exact eq _ _ x a (a.convert ⟨fun p nq => p (h.mpr nq),fun q np => q (h.mp np)⟩)

end Concise.Screen
