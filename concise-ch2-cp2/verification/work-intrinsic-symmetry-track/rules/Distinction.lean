namespace Concise.Screen
open LogicalStrength Tagged HelperLogic
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Joint
universe u v w
variable {X : Type} {K : X → X → X → Prop} {e f o : X}

/-- Distinguishable by a pair of actual table readings. -/
def different (K : X → X → X → Prop) (P Q : Prop) : Prop :=
  ∃ x y, ReadsBit K P x ∧ ReadsBit K Q y ∧ x ≠ y

theorem crossed (s : OrbitSource K e f o) {P Q : Prop} (yes : P) (no : ¬Q) :
    different K P Q := by
  obtain ⟨x,r⟩ := (s.readable P).mpr (.inl yes)
  obtain ⟨y,t⟩ := (s.readable Q).mpr (.inr no)
  refine ⟨x,y,r,t,?_⟩
  rintro rfl
  exact no (t.2.mpr (r.2.mp yes))

theorem flip {P Q : Prop} (d : different K P Q) : different K Q P := by
  obtain ⟨x,y,a,b,n⟩ := d
  exact ⟨y,x,b,a,fun h => n h.symm⟩

theorem different_exact (s : OrbitSource K e f o) (P Q : Prop) :
    different K P Q ↔ (P ∧ ¬Q) ∨ (Q ∧ ¬P) := by
  constructor
  · rintro ⟨x,y,a,b,n⟩
    have miss (eq : P ↔ Q) : False := n (s.unique_bit (a.convert eq) b)
    rcases (s.readable P).mp ⟨x,a⟩ with p|p
    · exact .inl ⟨p,fun q => miss ⟨fun _ => q,fun _ => p⟩⟩
    rcases (s.readable Q).mp ⟨y,b⟩ with q|q
    · exact .inr ⟨q,p⟩
    exact (miss ⟨fun h => (p h).elim,fun h => (q h).elim⟩).elim
  rintro (⟨p,q⟩|⟨q,p⟩)
  · exact crossed s p q
  exact flip (crossed s q p)

theorem silence (s : OrbitSource K e f o) (P Q : Prop) :
    ¬ different K P Q ↔ ((¬P) ↔ (¬Q)) := by
  constructor
  · exact fun no => ⟨fun p q => no (flip (crossed s q p)),fun q p => no (crossed s p q)⟩
  intro eq d
  rcases (different_exact s P Q).mp d with ⟨p,q⟩|⟨q,p⟩
  · exact eq.mpr q p
  exact eq.mp p q

theorem depth (w : WholeComparison K) (n : Nat) (P : Prop) : fold_record K n P ↔ P := by
  obtain ⟨e,f,o,test,prod⟩ := w.trial
  have r := w.returns test prod
  induction n with
  | zero => exact Iff.rfl
  | succ n h =>
    exact (Range.early_iff r _).trans ((r.source.verified _).trans h)

theorem observed_depth (w : WholeComparison K) (n m : Nat) (P Q : Prop) :
    different K (fold_record K n P) (fold_record K m Q) ↔ different K P Q := by
  constructor
  · rintro ⟨x,y,a,b,h⟩
    exact ⟨x,y,a.convert (depth w n P),b.convert (depth w m Q),h⟩
  rintro ⟨x,y,a,b,h⟩
  exact ⟨x,y,a.convert (depth w n P).symm,b.convert (depth w m Q).symm,h⟩

/-- One coordinate and one possible value must have incompatible
    recorded answers at some pair of finite depths. -/
def distinguishes (K : X → X → X → Prop) {α : Sort v} {β : α → Sort w}
    (a b : (i : α) → β i) :=
  ∃ i z n m, different K (fold_record K n (a i=z)) (fold_record K m (b i=z))

def separatesMaps (K : X → X → X → Prop) :=
  ∀ {α : Sort v} {β : α → Sort w} (a b : (i : α) → β i), ¬ distinguishes K a b → a=b

theorem distinguish_iff (w : WholeComparison K) {α : Sort v} {β : α → Sort w}
    (a b : (i : α) → β i) : distinguishes K a b ↔ ∃ i, a i ≠ b i := by
  obtain ⟨e,f,o,test,prod⟩ := w.trial
  have s := (w.returns test prod).source
  constructor
  · rintro ⟨i,z,n,m,d⟩
    have hit := (observed_depth w n m _ _).mp d
    refine ⟨i,fun eq => ?_⟩
    exact (silence s _ _).mpr (by rw [eq]) hit
  rintro ⟨i,ne⟩
  exact ⟨i,a i,1,1,(observed_depth w 1 1 _ _).mpr (crossed s rfl (fun e => ne e.symm))⟩

theorem maps_exact (w : WholeComparison K) :
    separatesMaps.{1,u+1} K ↔ pointwise.{1,u+1} ∧ stableEq.{u} := by
  constructor
  · intro sep
    constructor
    · intro α β a b h
      apply sep a b
      intro d
      obtain ⟨i,ne⟩ := (distinguish_iff w a b).mp d
      exact ne (h i)
    intro α x y nn
    let a : Unit → α := fun _ => x
    let b : Unit → α := fun _ => y
    refine congrArg (fun f : Unit → α => f ()) (show a=b from ?_)
    apply sep a b
    intro d
    obtain ⟨_,ne⟩ := (distinguish_iff w a b).mp d
    exact nn ne
  rintro ⟨fe,stable⟩ α β a b no
  exact fe (fun i => stable (fun ne => no ((distinguish_iff w a b).mpr ⟨i,ne⟩)))

def negativeCoverage (K : X → X → X → Prop) :=
  ∀ P : Prop, ∃ x, ReadsBit K (¬P) x

theorem negative_exact (s : OrbitSource K e f o) : negativeCoverage K ↔ weakExcluded :=
  ⟨fun h p => (s.readable (¬p)).mp (h p),fun h p => (s.readable (¬p)).mpr (h p)⟩

theorem nine_table (w : WholeComparison K) :
    nine.{u} ↔ separatesMaps.{1,u+1} K ∧ negativeCoverage K := by
  obtain ⟨e,f,o,test,prod⟩ := w.trial
  have s := (w.returns test prod).source
  apply Iff.trans nine_alternate
  apply Iff.trans _ (and_congr (maps_exact w) (negative_exact s)).symm
  exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩,fun h => ⟨h.1.1,h.1.2,h.2⟩⟩
end Concise.Screen
