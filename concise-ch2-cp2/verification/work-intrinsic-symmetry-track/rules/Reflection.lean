namespace Concise.Screen
open LogicalStrength Tagged HelperLogic
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Joint
universe u v w
variable {X : Type} {K : X → X → X → Prop} {e f o : X}

universe w_1

/-- Identification of propositions on which no finite pair of
    table tests ever disagrees. -/
def separates (K : X → X → X → Prop) :=
  ∀ P Q : Prop, (∀ n m, ¬ different K (fold_record K n P) (fold_record K m Q)) → P=Q

theorem separates_iff (w : WholeComparison K) :
    separates K ↔ propEquality ∧ (∀ P : Prop, P ∨ ¬P) := by
  obtain ⟨e,f,o,test,prod⟩ := w.trial
  have s := (w.returns test prod).source
  constructor
  · intro sep
    have same {P Q : Prop} (eq : (¬P) ↔ (¬Q)) : P=Q :=
      sep P Q (fun n m d => (silence s P Q).mpr eq ((observed_depth w n m P Q).mp d))
    refine ⟨fun P Q t => same ⟨fun hp q => hp (t.mpr q),fun hq p => hq (t.mp p)⟩,?_⟩
    intro P
    have eq : (P ∨ ¬P) = True := same
      ⟨fun no _ => no (.inr (fun p => no (.inl p))),fun no _ => no True.intro⟩
    exact Eq.mpr eq True.intro
  rintro ⟨pe,em⟩ P Q h
  have fall := (silence s P Q).mp (h 0 0)
  exact pe _ _ ⟨fun p => (em Q).resolve_right (fun nq => fall.mpr nq p),
    fun q => (em P).resolve_right (fun np => fall.mp np q)⟩

theorem maps_relative (w : WholeComparison K) (em : ∀ P : Prop, P ∨ ¬P) :
    separatesMaps.{v,u} K ↔ pointwise.{v,u} := by
  constructor
  · intro h α β a b eq
    apply h a b
    intro d
    obtain ⟨i,ne⟩ := (distinguish_iff w a b).mp d
    exact ne (eq i)
  intro h α β a b no
  exact h (fun i => (em (a i = b i)).resolve_right
    (fun ne => no ((distinguish_iff w a b).mpr ⟨i,ne⟩)))

theorem complete_iff (w : WholeComparison K) :
    historical.{u,v,w_1} ∧ reflects ↔
      separates K ∧ separatesMaps.{v,w_1} K ∧ separatesMaps.{1,u+1} K := by
  apply Iff.trans reflection_exact
  constructor
  · rintro ⟨pe,fe,vf,em⟩
    exact ⟨(separates_iff w).mpr ⟨pe,em⟩,
      (maps_relative w em).mpr fe,(maps_relative w em).mpr vf⟩
  rintro ⟨sep,a,b⟩
  obtain ⟨pe,em⟩ := (separates_iff w).mp sep
  exact ⟨pe,(maps_relative w em).mp a,(maps_relative w em).mp b,em⟩

theorem residual_exact (w : WholeComparison K) (h : historical.{u,v,w_1}) :
    (separates K ↔ propEquality) ∧ (separates K ↔ reflects) ∧
    (separates K ↔ involutive) := by
  have eq : separates K ↔ propEquality := ⟨fun s => ((separates_iff w).mp s).1,
    fun pe => (separates_iff w).mpr ⟨pe,((historical_relative pe).mp h).2.2⟩⟩
  exact ⟨eq,eq.trans (residual h).1,(eq.trans (residual h).1).trans (residual h).2⟩

theorem observational_eq (w : WholeComparison K) (h : historical.{u,v,w_1}) (P Q : Prop) :
    (∀ n m, ¬ different K (fold_record K n P) (fold_record K m Q)) ↔ (¬¬P)=(¬¬Q) := by
  obtain ⟨e,f,o,test,prod⟩ := w.trial
  have s := (w.returns test prod).source
  have weak := (compression_lower (compression.mp h)).2.2.1
  apply Iff.trans _ (double_test (two_exact.mp h.1.1) h.1.2.2.2.2.2.1 weak P Q).symm
  apply Iff.trans _ (silence s P Q)
  exact ⟨fun all => all 0 0,fun no n m hit => no ((observed_depth w n m P Q).mp hit)⟩

theorem double_bit (s : OrbitSource K e f o) (weak : weakExcluded) (P : Prop) :
    ∃ x, ReadsBit K (¬¬P) x ∧ ∀ y, ReadsBit K (¬¬P) y → y=x := by
  have d : (¬¬P) ∨ ¬¬¬P := (weak P).elim (fun no => .inr (fun yes => yes no)) Or.inl
  obtain ⟨x,r⟩ := (s.readable _).mpr d
  exact ⟨x,r,fun _ a => s.unique_bit a r⟩

theorem double_eq (w : WholeComparison K) (h : historical.{u,v,w_1}) (P Q : Prop) :
    (∃ x, ReadsBit K (¬¬P) x ∧ ReadsBit K (¬¬Q) x) ↔ (¬¬P)=(¬¬Q) := by
  obtain ⟨e,f,o,test,prod⟩ := w.trial
  have s := (w.returns test prod).source
  have weak := (compression_lower (compression.mp h)).2.2.1
  constructor
  · rintro ⟨_,a,b⟩
    have eq := a.2.trans b.2.symm
    exact (double_test (two_exact.mp h.1.1) h.1.2.2.2.2.2.1 weak P Q).mpr
      ⟨fun np q => eq.mpr (fun nq => nq q) np,fun nq p => eq.mp (fun np => np p) nq⟩
  intro eq
  obtain ⟨x,r,_⟩ := double_bit s weak P
  exact ⟨x,r,eq ▸ r⟩

theorem double_and (P Q : Prop) : (¬¬P ∧ ¬¬Q) ↔ ¬¬(P ∧ Q) :=
  ⟨fun h n => h.1 (fun p => h.2 (fun q => n ⟨p,q⟩)),
    fun h => ⟨fun np => h (fun a => np a.1),fun nq => h (fun a => nq a.2)⟩⟩

theorem double_or (weak : weakExcluded) (P Q : Prop) : (¬¬P ∨ ¬¬Q) ↔ ¬¬(P ∨ Q) := by
  constructor
  · rintro (a|b) n
    · exact a (fun p => n (.inl p))
    exact b (fun q => n (.inr q))
  intro nn
  rcases weak P with no|yes
  · exact .inr (fun nq => nn (fun h => h.elim no nq))
  exact .inl yes

theorem double_arrow (P Q : Prop) : ((¬¬P) → ¬¬Q) ↔ ¬¬(P → Q) :=
  ⟨fun f n => f (fun np => n (fun p => (np p).elim)) (fun q => n (fun _ => q)),
   fun n np nq => n (fun f => np (fun p => nq (f p)))⟩

theorem laws (s : OrbitSource K e f o) (weak : weakExcluded)
    {P Q : Prop} {x y : X} (a : ReadsBit K (¬¬P) x) (b : ReadsBit K (¬¬Q) y) (z : X) :
    (TableConjunction K x y z ↔ ReadsBit K (¬¬(P ∧ Q)) z) ∧
    (TableDisjunction K x y z ↔ ReadsBit K (¬¬(P ∨ Q)) z) ∧
    (TableImplication K x y z ↔ ReadsBit K (¬¬(P → Q)) z) ∧
    (TableNegation K x z ↔ ReadsBit K (¬¬(¬P)) z) := by
  have move {A B : Prop} (eq : A ↔ B) : ReadsBit K A z ↔ ReadsBit K B z :=
    ⟨fun a => a.convert eq,fun b => b.convert eq.symm⟩
  have binary := s.read_binary a b z
  exact ⟨binary.1.trans (move (double_and P Q)),binary.2.trans (move (double_or weak P Q)),
    (s.read_implication a b z).trans (move (double_arrow P Q)),s.read_negation a z⟩

theorem disjunction_cost :
    (∀ P Q : Prop, (¬¬P ∨ ¬¬Q) ↔ ¬¬(P ∨ Q)) ↔ weakExcluded := by
  constructor
  · intro h P
    rcases (h P (¬P)).mpr (fun n => n (.inr (fun p => n (.inl p)))) with yes|no
    · exact .inr yes
    exact .inl (fun p => no (fun np => np p))
  exact double_or
end Concise.Screen
