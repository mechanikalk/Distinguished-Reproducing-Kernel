import BranchRelayPrepare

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

/-- Each endpoint names a joint row. A lossless description of
    those rows requires exactly the height of the square chain. -/
theorem branch_relay_width (w : rw_marked Q e o f M D P) (ee : Q e e)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e)
    (turn : ∃ I, SameViews Q I ∧ ∀ i j, ReadThrough Q I I i j ↔ Links K i j) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let indexed := fun d (F : (X → X → Prop) → Prop) =>
      ∃ I : X → (X → X → Prop) → Prop,
        (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
        (∀ U, F U ↔ ∃ i, I i U) ∧
        ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
          ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let injects := fun (T : (X → X → Prop) → Prop) b =>
      ∃ get : (X → X → Prop) → X → X → Prop,
        (∀ A, T A → level b Q (get A)) ∧
        ∀ A B, T A → T B → (equal (get A) (get B) ↔ equal A B)
    let width := fun t (test : X → Prop) r => rc_count Q e o r ∧
      ∀ h b, rpow_at Q e o t h b → (test b ↔ ¬ ro_less Q e o h r)
    let gate := fun i j => Q i j ∨ Links K i j
    let twin := fun (U : X → X → Prop) i j => U i j ∨ ReadThrough Q U (Links K) i j
    let represents := fun A B => (blank A ∧ blank B) ∨ ∃ U, root A U ∧ equal B (twin U)
    let atGate := fun A i j => ∃ B : X → X → Prop, represents A B ∧ B i j
    let gateMatch := fun (B : X → X → Prop) i j z => (∀ k, B i k ↔ gate z k) ∧ B z j
    let gateStep := fun i j z => ∃ A B, represents A B ∧ gateMatch B i j z
    let gateWalk := fun h (W : X → X → X → Prop) =>
      ∀ P : X → (X → X → X → Prop) → Prop,
        (∀ k, SameRow Q k o → P k (fun i _ z => SameRow gate i z)) →
        (∀ k l (D : X → X → X → Prop), rc_count Q e o k → IntrinsicSum Q k e l → P k D →
          P l (fun i j z => ∃ x, gateStep i j x ∧ D x j z)) → P h W
    let gateNames := fun (W : X → X → X → Prop) i j (T : X → X → Prop) =>
      ∃ z, W i j z ∧ ∀ x y, T x y ↔ gate z x
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d → ∀ W, gateWalk n W → ∀ R i j, atGate R i j →
      indexed d (gateNames W i j) ∧ width t (injects (gateNames W i j)) n := by
  intro equal move stage level indexed blank root injects width gate
  intro twin represents atGate gateMatch gateStep gateWalk gateNames
  intro t n d two power W walk R i j hr
  obtain ⟨I,full,onto,faith⟩ :=
    branch_relay_count w ee face sq miss turn t n d two power W walk R i j hr
  have index : indexed d (gateNames W i j) := by
    refine ⟨fun k T => ∃ z, I k z ∧ ∀ x y, T x y ↔ gate z x,?_,?_,?_⟩
    · intro k hk low
      obtain ⟨z,iz⟩ := full k hk low
      exact ⟨fun x _ => gate z x,z,iz,fun _ _ => Iff.rfl⟩
    · intro T
      constructor
      · rintro ⟨z,p,law⟩
        obtain ⟨k,a⟩ := (onto z).mp p
        exact ⟨k,z,a,law⟩
      rintro ⟨k,z,a,law⟩
      exact ⟨z,(onto z).mpr ⟨k,a⟩,law⟩
    rintro k T ⟨z,a,law⟩
    obtain ⟨hk,low,rule⟩ := faith k z a
    refine ⟨hk,low,?_⟩
    rintro l U ⟨v,b,read⟩
    exact (rule l v b).trans
      ⟨fun same x y => (law x y).trans ((same x).trans (read x y).symm),
        fun same x => (law x e).symm.trans ((same x e).trans (read x e))⟩
  exact ⟨index,rpow_count power,fun h b hb =>
    branch_scale_encode w ee t n d h b two power hb _ index⟩

#print axioms branch_relay_width
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
