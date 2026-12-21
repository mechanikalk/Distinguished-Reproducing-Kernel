import BranchRelayCount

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

/-- Any fixed list of raw cells covering every positive reading on
    represented inputs needs at least the recovered power of slots. Each
    slot may have several names with the same contacts. Slots may repeat
    or be unused. No condition is imposed on negative readings. -/
theorem branch_relay_cover (w : rw_marked Q e o f M D P) (ee : Q e e)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e)
    (turn : ∃ I, SameViews Q I ∧ ∀ i j, ReadThrough Q I I i j ↔ Links K i j) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let gate := fun i j => Q i j ∨ Links K i j
    let twin := fun (U : X → X → Prop) i j => U i j ∨ ReadThrough Q U (Links K) i j
    let represents := fun A B => (blank A ∧ blank B) ∨ ∃ U, root A U ∧ equal B (twin U)
    let twinSteps := fun h (J : (X → X → Prop) → X → X → Prop) =>
      ∀ P : X → ((X → X → Prop) → X → X → Prop) → Prop,
        (∀ i, SameRow Q i o → P i (fun U => U)) →
        (∀ i j A, rc_count Q e o i → IntrinsicSum Q i e j → P i A →
          P j (fun U => ReadThrough gate (A U) (A U))) → P h J
    let atGate := fun A i j => ∃ B : X → X → Prop, represents A B ∧ B i j
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d → ∀ J, twinSteps n J → ∀ R i j, atGate R i j →
      ∀ k (H : X → X → X → Prop), rc_count Q e o k →
        (∀ u v x y z l, H u x y → H v z l → SameRow Q u v →
          ∀ A, atGate A x y → atGate A z l) →
        (∀ A B, represents A B → J B i j →
          ∃ u x y, rc_count Q e o u ∧ ro_less Q e o u k ∧ H u x y ∧ B x y) →
        ¬ ro_less Q e o k d := by
  intro equal blank root gate twin represents twinSteps atGate
  let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
  let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
  let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
  let indexed := fun d (F : (X → X → Prop) → Prop) =>
      ∃ I : X → (X → X → Prop) → Prop,
        (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
        (∀ U, F U ↔ ∃ i, I i U) ∧
        ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
          ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
  intro t n d two power J path R i j hr k H hk fixed cover
  have r := (branch_relay_cell w ee face sq miss turn R i j hr).1
  have hd := (branch_count w two power).1
  have items := branch_index_level w ee t n d two power R r
  let slot := fun u (T : X → X → Prop) => rc_count Q e o u ∧ ro_less Q e o u k ∧
    ∀ x y, T x y ↔ Q u x
  have slots : indexed k (fun T => ∃ u, slot u T) := by
    refine ⟨slot,?_,fun _ => Iff.rfl,?_⟩
    · intro u hu low
      exact ⟨fun x _ => Q u x,hu,low,fun _ _ => Iff.rfl⟩
    rintro u T ⟨hu,low,a⟩
    refine ⟨hu,low,?_⟩
    rintro v U ⟨_,_,b⟩
    exact ⟨fun same x y => (a x y).trans ((same x).trans (b x y).symm),
      fun eq x => (a x e).symm.trans ((eq x e).trans (b x e))⟩
  let seen := fun A T => ∃ u x y, slot u T ∧ H u x y ∧ atGate A x y
  have all (A : X → X → Prop) (a : level d R A) : ∃ T, seen A T := by
    obtain ⟨B,rep,_⟩ := (branch_twin_total w ee face sq miss turn A).mp
      (.inl (branch_last Q e o d R A a))
    have yes := (branch_relay_read w ee face sq miss turn t n d two power J path R i j
      hr A B rep).mpr a
    obtain ⟨u,x,y,hu,low,test,hit⟩ := cover A B rep yes
    exact ⟨fun z _ => Q u z,u,x,y,⟨hu,low,fun _ _ => Iff.rfl⟩,test,B,rep,hit⟩
  have carry (A U T : X → X → Prop) (_ : level d R A) (_ : level d R U)
      (eq : equal A U) (a : seen A T) : seen U T := by
    obtain ⟨u,x,y,mark,test,hit⟩ := a
    exact ⟨u,x,y,mark,test,((branch_relay_cell w ee face sq miss turn A x y hit).2 U).mpr eq⟩
  obtain ⟨get,read,_⟩ := branch_wire_select w d hd (level d R) items
    (fun A U a u => (branch_table_test w ee d R A a).2 U u) seen all carry
  have here (A : X → X → Prop) (a : level d R A) : seen A (get A) := by
    obtain ⟨T,⟨u,x,y,mark,test,hit⟩,eq⟩ := read A a
    exact ⟨u,x,y,⟨mark.1,mark.2.1,fun z l => (eq z l).trans (mark.2.2 z l)⟩,test,hit⟩
  have reflect (A U : X → X → Prop) (a : level d R A) (b : level d R U)
      (eq : equal (get A) (get U)) : equal A U := by
    obtain ⟨u,x,y,left,one,ax⟩ := here A a
    obtain ⟨v,z,l,right,two,uz⟩ := here U b
    have same : SameRow Q u v := fun c =>
      (left.2.2 c e).symm.trans ((eq c e).trans (right.2.2 c e))
    have az := fixed u v x y z l one two same A ax
    exact ((branch_relay_cell w ee face sq miss turn A z l az).2 U).mp uz
  obtain ⟨G,size,image⟩ := branch_distinct_images w d hd (level d R) items get reflect
  refine branch_size_mono w d k hd hk G _ size slots ?_
  intro T t
  obtain ⟨A,a,eq⟩ := image T t
  obtain ⟨u,_,_,mark,_,_⟩ := here A a
  exact ⟨u,mark.1,mark.2.1,fun x y => (eq x y).symm.trans (mark.2.2 x y)⟩

#print axioms branch_relay_cover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
