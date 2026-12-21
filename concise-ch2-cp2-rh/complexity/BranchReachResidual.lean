import BranchReachLocal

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

/-- Following the negative choices through a prefix leaves one
    common continuation on every input missing the charged parts. -/
theorem branch_reach_residual (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let indexed := fun d (F : (X → X → Prop) → Prop) =>
      ∃ I : X → (X → X → Prop) → Prop,
        (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
        (∀ U, F U ↔ ∃ i, I i U) ∧
        ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
          ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let contact := fun (U V : X → X → Prop) => ∃ i j, U i j ∧ V i j
    let appears := fun d R (F : (X → X → Prop) → Prop) T =>
      named T ∧ ∀ A, level d R A → (F A ↔ contact A T)
    let oneSource := fun d R F => binary d R F ∧ ∃ T, appears d R F T
    let inquiries := fun (C : ((X → X → Prop) → Prop) → Prop)
        (J : (((X → X → Prop) → Prop) → Prop) → Prop) h V =>
      ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ i T, rc_count Q e o i → P i (fun _ => T)) →
        (∀ i j B Y Z W, rc_count Q e o i → IntrinsicSum Q i e j → J B → P i Y → P i Z →
          (∀ F, C F → (B F → equal (W F) (Y F)) ∧ (¬ B F → equal (W F) (Z F))) →
          P j W) → P h V
    let localTo := fun d R b A (B : ((X → X → Prop) → Prop) → Prop) =>
      ∀ F, oneSource d R F → B F → finds b A F
    let residue := fun b (H : (X → X → Prop) → Prop) (F : (X → X → Prop) → Prop) =>
      ∀ A, H A → ¬ finds b A F
    ∀ d R q b J, (∀ B, J B → ∃ A, level q R A ∧ localTo d R b A B) →
      ∀ i V, inquiries (oneSource d R) J i V →
        ∀ p h, rc_count Q e o p → rc_count Q e o h → IntrinsicSum Q h p i →
          ∃ H k W, binary q R H ∧ (∀ A, H A → level q R A) ∧ rc_count Q e o k ∧
            ¬ ro_less Q e o p k ∧ indexed k H ∧ inquiries (oneSource d R) J h W ∧
            ∀ F, oneSource d R F → residue b H F → equal (V F) (W F) := by
  intro equal move stage level stable binary finds indexed blank named
  intro contact appears oneSource inquiries localTo residue
  intro d R q b J tests i V path
  let leftOver := fun p h (U : ((X → X → Prop) → Prop) → X → X → Prop) =>
    ∃ H k W, binary q R H ∧ (∀ A, H A → level q R A) ∧ rc_count Q e o k ∧
      ¬ ro_less Q e o p k ∧ indexed k H ∧ inquiries (oneSource d R) J h W ∧
      ∀ F, oneSource d R F → residue b H F → equal (U F) (W F)
  let held := fun j U => inquiries (oneSource d R) J j U ∧
    ∀ p h, rc_count Q e o p → rc_count Q e o h → IntrinsicSum Q h p j → leftOver p h U
  have keep (p h : X) (hp : rc_count Q e o p)
      (U : ((X → X → Prop) → Prop) → X → X → Prop)
      (sub : inquiries (oneSource d R) J h U) : leftOver p h U := by
    let empty := fun _ : X → X → Prop => ¬ Q e e
    have zero := (branch_bounds w p hp).1
    refine ⟨empty,o,U,⟨fun _ _ _ => Iff.rfl,fun _ _ => .inr (fun p => p ee)⟩,
      fun _ p => (p ee).elim,zero.1,zero.2,?_,sub,fun _ _ _ _ _ => Iff.rfl⟩
    refine ⟨fun _ A => empty A,?_,?_,fun _ _ p => (p ee).elim⟩
    · exact fun j hj lt => ((branch_bounds w j hj).1.2 lt).elim
    intro A
    refine ⟨fun p => ⟨o,p⟩,?_⟩
    rintro ⟨_,p⟩
    exact p
  suffices full : held i V from full.2
  refine path held ?_ ?_
  · intro j T hj
    exact ⟨fun _ leaf _ => leaf j T hj,fun p h hp hh _ =>
      keep p h hp (fun _ => T) (fun _ leaf _ => leaf h T hh)⟩
  intro j l B Y Z U hj step asked yes no route
  have split (k : X) (jk : IntrinsicSum Q j e k) : inquiries (oneSource d R) J k U :=
    fun P leaf ask => ask j k B Y Z U hj jk asked
      (yes.1 P leaf ask) (no.1 P leaf ask) route
  refine ⟨split l step,?_⟩
  intro p h hp hh sum
  rcases rc_cases hp with zero|⟨r,hr,rp⟩
  · have lh := am_rev ((rc_add_zero w zero).mp sum)
    exact keep p h hp U (split h ((ag_rows w am_refl am_refl lh).mp step))
  obtain ⟨s,hs⟩ := (an_group w).reversible.toProbeSum.total h r
  have sj := rc_injective w ((rc_add_step w rp hs).mp sum) step am_refl
  obtain ⟨H,k,W,test,inside,hk,bound,idx,sub,quiet⟩ :=
    no.2 r h hr hh ((ag_rows w am_refl am_refl sj).mp hs)
  obtain ⟨A,a,read⟩ := tests B asked
  obtain ⟨ok,m,hm,room,size⟩ := branch_extend_support w ee q R A a r p hr rp H test k hk bound idx
  refine ⟨fun D => H D ∨ equal A D,m,W,ok,?_,hm,room,size,sub,?_⟩
  · rintro D (x|eq)
    · exact inside D x
    exact branch_change Q e o q R A D a eq
  intro F f silent
  have miss : ¬ B F := fun hit => silent A (.inr (fun _ _ => Iff.rfl)) (read F f hit)
  have same := quiet F f (fun D x => silent D (.inl x))
  exact fun x y => ((route F f).2 miss x y).trans (same x y)

#print axioms branch_reach_residual
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
