import BranchFootStage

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

/-- Following the blank through a raw inquiry tree gives one fixed
    list of cells. Every input missing that list has the same entire output
    as the blank, including when the path ends early. -/
theorem branch_foot_reverse (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let off := fun _ : X → X → Prop => ¬ Q e e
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
    let atGate := fun A i j => ∃ B : X → X → Prop, represents A B ∧ B i j
    let rawSlots := fun k (H : X → X → X → Prop) =>
      (∀ u, rc_count Q e o u → ro_less Q e o u k → ∃ x y, H u x y) ∧
      ∀ u v x y z l, H u x y → H v z l → SameRow Q u v →
        ∀ A, atGate A x y → atGate A z l
    let rawHit := fun k (H : X → X → X → Prop) (B : X → X → Prop) =>
      ∃ u x y, rc_count Q e o u ∧ ro_less Q e o u k ∧ H u x y ∧ B x y
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R → ∀ k V, inquiries (oneSource d R) (throughStage d R o) k V →
        ∃ m H, IntrinsicSum Q d d m ∧ rawSlots k H ∧
          ∀ F, oneSource d R F → ¬ rawHit k H (bothChildren m R F) → equal (V off) (V F) := by
  intro equal move stage level stable binary blank named root off
  intro contact appears oneSource raw inquiries gate twin represents siblings bothChildren
  intro twinSteps twinReading within throughStage atGate rawSlots rawHit
  intro t n d two power R r k V path
  obtain ⟨m,dbl⟩ := (an_group w).reversible.toProbeSum.total d d
  have zero := (branch_sparse_domain w ee back face sq miss turn t n d two power R r).2.1.1
  have cell (B : ((X → X → Prop) → Prop) → Prop) (test : throughStage d R o B) :
      ∃ x y, ∀ F, oneSource d R F → B F → bothChildren m R F x y := by
    obtain ⟨a,bound,c,J,x,y,dd,steps,read⟩ := test
    have start : ∀ U, equal (J U) U := by
      refine steps (fun i D => ¬ ro_less Q e o o i → ∀ U, equal (D U) U) ?_ ?_ bound.2
      · exact fun _ _ _ _ _ _ => Iff.rfl
      intro i j _ hi next _ no
      exact ((branch_bounds w i hi).1.2
        ((branch_inquiry_next w i j o hi next (rc_null am_refl)).mp no)).elim
    refine ⟨x,y,?_⟩
    intro F f hit
    have u := branch_twin_input w ee back face sq miss turn t n d two power R r c dd F f
    have v := branch_twin_input w ee back face sq miss turn t n d two power R r m dbl F f
    have same := (branch_relay_same w ee face sq miss turn _ _ _ _ u v).mp (fun _ _ => Iff.rfl)
    exact (same x y).mp ((start _ x y).mp ((read F f).mpr hit))
  refine ⟨m,?_⟩
  have keep : ∃ H, rawSlots k H ∧
      ∀ F, oneSource d R F → ¬ rawHit k H (bothChildren m R F) → equal (V off) (V F) := by
    refine path (fun i W => ∃ H, rawSlots i H ∧
      ∀ F, oneSource d R F → ¬ rawHit i H (bothChildren m R F) → equal (W off) (W F)) ?_ ?_
    · intro i T _
      let H := fun (_ x y : X) => ∀ A, atGate A x y ↔ atGate A e e
      exact ⟨H,⟨fun _ _ _ => ⟨e,e,fun _ => Iff.rfl⟩,
        fun _ _ _ _ _ _ p q _ A hit => (q A).mpr ((p A).mp hit)⟩,fun _ _ _ _ _ => Iff.rfl⟩
    rintro i j B Y Z W hi step test _ ⟨H,slots,quiet⟩ route
    obtain ⟨x,y,read⟩ := cell B test
    have missed : ¬ B off := by
      intro hit
      obtain ⟨_,_,p,_⟩ := read off zero hit
      exact p ee
    let D := fun u z l => (ro_less Q e o u i ∧ H u z l) ∨
      (SameRow Q u i ∧ ∀ A, atGate A z l ↔ atGate A x y)
    have last : D i x y := .inr ⟨am_refl,fun _ => Iff.rfl⟩
    refine ⟨D,⟨?_,?_⟩,?_⟩
    · intro u hu lt
      rcases branch_cut_successor w hi step hu lt with low|same
      · obtain ⟨z,l,a⟩ := slots.1 u hu low
        exact ⟨z,l,.inl ⟨low,a⟩⟩
      exact ⟨x,y,.inr ⟨same,fun _ => Iff.rfl⟩⟩
    · intro u v a b z l first second uv A hit
      rcases first with ⟨low,p⟩|⟨same,p⟩
      · rcases second with ⟨_,q⟩|⟨vi,_⟩
        · exact slots.2 u v a b z l p q uv A hit
        exact (ro_strict w low (am_trans uv vi)).elim
      rcases second with ⟨low,_⟩|⟨_,q⟩
      · exact (ro_strict w low (am_trans (am_rev uv) same)).elim
      exact (q A).mpr ((p A).mp hit)
    intro F f no
    have skip : ¬ B F := fun hit => no ⟨i,x,y,hi,roc_next w step,last,read F f hit⟩
    have rest : ¬ rawHit i H (bothChildren m R F) := by
      rintro ⟨u,a,b,hu,low,p,hit⟩
      exact no ⟨u,a,b,hu,ro_trans w low (roc_next w step),.inl ⟨low,p⟩,hit⟩
    exact fun a b => ((route off zero).2 missed a b).trans
      ((quiet F f rest a b).trans ((route F f).2 skip a b).symm)
  obtain ⟨H,slots,quiet⟩ := keep
  exact ⟨H,dbl,slots,quiet⟩

#print axioms branch_foot_reverse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
