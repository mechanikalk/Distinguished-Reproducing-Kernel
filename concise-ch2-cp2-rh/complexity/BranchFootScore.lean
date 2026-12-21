import BranchFootChanges

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q M D P R S T : X → X → Prop}
variable {K L : X → X → X → Prop} {e o f a b c d n t u v x y z : X}

variable {A B U V W : X → X → Prop} {i j k m : X}
variable {F G H : (X → X → Prop) → Prop} {l p q h : X}
variable {Y Z C E : X → X → Prop}

/-- The exact raw cost of a definite invariant question is the
    number of individual marks which change its answer from the blank.
    Neither a route nor a choice of cells enters this count. -/
theorem branch_foot_score (w : rw_marked Q e o f M D P) (ee : Q e e)
    (back : ∀ i j, Q i j ↔ Links L i j)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e)
    (turn : ∃ I, SameViews Q I ∧ ∀ i j, ReadThrough Q I I i j ↔ Links K i j) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → (F U ↔ G U)
    let indexed := fun d (F : (X → X → Prop) → Prop) =>
      ∃ I : X → (X → X → Prop) → Prop,
        (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
        (∀ U, F U ↔ ∃ i, I i U) ∧
        ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
          ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let off := fun _ : X → X → Prop => ¬ Q e e
    let point := fun A => fun V => equal A V
    let contact := fun (U V : X → X → Prop) => ∃ i j, U i j ∧ V i j
    let appears := fun d R (F : (X → X → Prop) → Prop) T =>
      named T ∧ ∀ A, level d R A → (F A ↔ contact A T)
    let oneSource := fun d R F => binary d R F ∧ ∃ T, appears d R F T
    let raw := fun d R (F : (X → X → Prop) → Prop) i j => ∃ A, level d R A ∧ F A ∧ A i j
    let inquiries := fun (C : ((X → X → Prop) → Prop) → Prop)
        (J : (((X → X → Prop) → Prop) → Prop) → Prop) h V =>
      ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ i T, rc_count Q e o i → P i (fun _ => T)) →
        (∀ i j B Y Z W, rc_count Q e o i → IntrinsicSum Q i e j → J B → P i Y → P i Z →
          (∀ F, C F → (B F → equal (W F) (Y F)) ∧ (¬ B F → equal (W F) (Z F))) →
          P j W) → P h V
    let agreeable := fun (L : ((X → X → Prop) → Prop) → (X → X → Prop) → Prop) F T =>
      ∀ U, equal T U → L F U
    let delivers := fun C J h L => ∃ V, inquiries C J h V ∧ ∀ F, C F → agreeable L F (V F)
    let markedBit := fun (B : ((X → X → Prop) → Prop) → Prop) F (U : X → X → Prop) =>
      U e e ↔ B F
    let respectsMarks := fun d R (B : ((X → X → Prop) → Prop) → Prop) =>
      (∀ F, oneSource d R F → B F ∨ ¬ B F) ∧
      ∀ F G, oneSource d R F → oneSource d R G → sameOn d R F G → (B F ↔ B G)
    let gate := fun i j => Q i j ∨ Links K i j
    let twin := fun (U : X → X → Prop) i j => U i j ∨ ReadThrough Q U (Links K) i j
    let represents := fun A B => (blank A ∧ blank B) ∨ ∃ U, root A U ∧ equal B (twin U)
    let siblings := fun (F : (X → X → Prop) → Prop) U => F (ReadThrough Q U U)
    let bothChildren := fun m R F => raw m R (siblings F)
    let twinSteps := fun h (J : (X → X → Prop) → X → X → Prop) =>
      ∀ P : X → ((X → X → Prop) → X → X → Prop) → Prop,
        (∀ i, SameRow Q i o → P i (fun U => U)) →
        (∀ i j A, rc_count Q e o i → IntrinsicSum Q i e j → P i A →
          P j (fun U => ReadThrough gate (A U) (A U))) → P h J
    let twinReading := fun d R i (B : ((X → X → Prop) → Prop) → Prop) =>
      ∃ m J x y, IntrinsicSum Q d d m ∧ twinSteps i J ∧
        ∀ F, oneSource d R F → (J (bothChildren m R F) x y ↔ B F)
    let within := fun d i => rc_count Q e o i ∧ ¬ ro_less Q e o d i
    let throughStage := fun d R h B => ∃ i, within h i ∧ twinReading d R i B
    let stageCost := fun d R h k L => delivers (oneSource d R) (throughStage d R h) k L
    let atGate := fun A i j => ∃ B : X → X → Prop, represents A B ∧ B i j
    let rawSlots := fun k (H : X → X → X → Prop) =>
      (∀ u, rc_count Q e o u → ro_less Q e o u k → ∃ x y, H u x y) ∧
      ∀ u v x y z l, H u x y → H v z l → SameRow Q u v →
        ∀ A, atGate A x y → atGate A z l
    let rawHit := fun k (H : X → X → X → Prop) (B : X → X → Prop) =>
      ∃ u x y, rc_count Q e o u ∧ ro_less Q e o u k ∧ H u x y ∧ B x y
    let nearBlank := fun d R b P => respectsMarks d R P ∧
      ∃ m H, IntrinsicSum Q d d m ∧ rawSlots b H ∧
        ∀ F, oneSource d R F → ¬ rawHit b H (bothChildren m R F) → (P off ↔ P F)
    let changes := fun d R (B : ((X → X → Prop) → Prop) → Prop) A =>
      level d R A ∧ ¬ (B off ↔ B (point A))
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R → ∀ B, respectsMarks d R B → ∀ c, rc_count Q e o c →
        indexed c (changes d R B) → ∀ k, rc_count Q e o k →
          (nearBlank d R k B ↔ ¬ ro_less Q e o k c) ∧
          (stageCost d R o k (markedBit B) ↔ ¬ ro_less Q e o k c) := by
  intro equal move stage level stable binary sameOn indexed blank named
  intro root off point contact appears oneSource raw inquiries agreeable delivers
  intro markedBit respectsMarks gate twin represents siblings bothChildren twinSteps twinReading within
  intro throughStage stageCost atGate rawSlots rawHit nearBlank changes
  intro t n d two power R r B test c hc idx k hk
  obtain ⟨_,base,thin,_⟩ := branch_sparse_domain w ee back face sq miss turn t n d two power R r
  have atPoint (A : X → X → Prop) (a : level d R A) (F : (X → X → Prop) → Prop)
      (f : oneSource d R F) (p : F A) : B (point A) ↔ B F :=
    test.2 _ F (base.2 A a) f (fun U u =>
      ⟨fun q => (f.1.1 A U q).mp p,fun z => thin F f A U a u p z⟩)
  have cost : stageCost d R o k (markedBit B) ↔ ¬ ro_less Q e o k c := by
    refine ((branch_foot_parents w ee back face sq miss turn t n d two power R r).2
      k hk (markedBit B)).trans ?_
    constructor
    · rintro ⟨H,s,T,bits,_,hs,bound,list,quiet,_⟩
      have left : T e e ↔ B off := quiet off base.1 (fun _ _ p => p ee) T (fun _ _ => Iff.rfl)
      have subset (A : X → X → Prop) (p : changes d R B A) : H A := by
        refine (bits.2 A p.1).resolve_right ?_
        intro no
        have right : T e e ↔ B (point A) := quiet _ (base.2 A p.1)
          (fun U u eq => no ((bits.1 A U eq).mpr u)) T (fun _ _ => Iff.rfl)
        exact p.2 (left.symm.trans right)
      have le := branch_size_mono w c s hc hs _ H idx list subset
      intro low
      rcases ro_total w (rc_self w hs) (rc_self w hk) with eq|lt|gt
      · exact le (ro_lt_rows w low (am_rev eq) am_refl)
      · exact le (ro_trans w lt low)
      exact bound gt
    intro enough
    have bits := (branch_foot_changes w ee back face sq miss turn t n d two power R r B test).1
    refine ⟨changes d R B,c,fun _ _ => B off,bits,fun _ p => p.1,hc,enough,idx,?_,?_⟩
    · intro F f quiet U eq
      refine (eq e e).symm.trans ?_
      rcases (branch_pool_count w ee back face sq miss turn t n d two power R r F f.1).1 with
        ⟨A,a,p⟩|missed
      · refine Iff.trans ?_ (atPoint A a F f p)
        have nn : ¬ ¬ (B off ↔ B (point A)) := fun h => quiet A ⟨a,h⟩ p
        exact ⟨fun y => (test.1 _ (base.2 A a)).resolve_right
          (fun no => nn (fun h => no (h.mp y))),fun z => (test.1 off base.1).resolve_right
          (fun no => nn (fun h => no (h.mpr z)))⟩
      exact test.2 off F base.1 f
        (fun A a => ⟨fun p => (p ee).elim,fun p => (missed ⟨A,a,p⟩).elim⟩)
    intro A a
    exact ⟨fun _ _ => B (point A),fun F f p U eq =>
      (eq e e).symm.trans (atPoint A a.1 F f p)⟩
  have same := branch_foot_reading w ee back face sq miss turn t n d two power R r k hk B
  exact ⟨⟨fun p => cost.mp (same.mp p).2,fun p => same.mpr ⟨test.1,cost.mpr p⟩⟩,cost⟩

#print axioms branch_foot_score
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
