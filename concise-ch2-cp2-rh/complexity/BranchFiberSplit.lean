import BranchFiberExtend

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

/-- Put the current answer on the two continuation records. The two
    transformations of the leaves use fixed opposite answer values.
    The original question and both path allowances are unchanged. -/
theorem branch_fiber_split (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let tags := fun (name : (X → X → Prop) → Prop → X → X → Prop) =>
      (∀ A, SameViews Q A → ∀ p : Prop, (p ∨ ¬ p) → root A (name A p)) ∧
      ∀ A B, SameViews Q A → SameViews Q B → ∀ p q : Prop, (p ∨ ¬ p) → (q ∨ ¬ q) →
        (equal (name A p) (name B q) ↔ equal A B ∧ (p ↔ q))
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let enlarge := fun (C : (((X → X → Prop) → Prop) → Prop)) (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) (V W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      S W ∨ ∀ F G, C F → C G → equal (V F) (V G) → equal (W F) (W G)
    let mix := fun (C : (((X → X → Prop) → Prop) → Prop)) (Y Z V : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, C F → C G → equal (Y F) (Y G) → equal (Z F) (Z G) → equal (V F) (V G)
    let probe := fun (C : (((X → X → Prop) → Prop) → Prop)) (M : (((X → X → Prop) → Prop) → X → X → Prop)) (B : (((X → X → Prop) → Prop) → Prop)) =>
      (∀ F, C F → B F ∨ ¬ B F) ∧
      ∀ F G, C F → C G → equal (M F) (M G) → (B F ↔ B G)
    let routes := fun (C B : (((X → X → Prop) → Prop) → Prop)) (Y Z V : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F, C F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))
    let fresh := fun (C : (((X → X → Prop) → Prop) → Prop)) (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      (∀ F, C F → named (W F)) ∧
      ∀ F, C F → ∀ i j, ∃ M, S M ∧
        ∀ G, C G → equal (M F) (M G) → (W F i j ↔ W G i j)
    let flexible := fun k h C L W =>
      ∀ P : X → X → (((X → X → Prop) → Prop) → Prop) → ((((X → X → Prop) → Prop) → X → X → Prop) → Prop) → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ i a D S T, rc_count Q e o i → rc_count Q e o a → P i a D S (fun _ => T)) →
        (∀ i a D S V U, fresh D S V → P i a D (enlarge D S V) U → P i a D S U) →
        (∀ i j a D (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) Y Z V U,
          rc_count Q e o i → IntrinsicSum Q i e j →
          S Y → S Z → mix D Y Z V → P i a D (enlarge D S V) U → P j a D S U) →
        (∀ i j a b (D : (((X → X → Prop) → Prop) → Prop)) (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) M B Y Z V,
          rc_count Q e o i → IntrinsicSum Q i e j →
          rc_count Q e o a → IntrinsicSum Q a e b →
          S M → probe D M B →
          P i a (fun F => D F ∧ B F) S Y → P i a (fun F => D F ∧ ¬ B F) S Z →
          routes D B Y Z V → P j b D S V) → P k h C L W
    let records := fun (C : (((X → X → Prop) → Prop) → Prop)) b (Y W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      (∀ F, C F → level b Q (Y F)) ∧
      ∀ F G, C F → C G → equal (Y F) (Y G) → equal (W F) (W G)
    let trail := fun k h C L W b =>
      ∃ Y, flexible k h C L Y ∧ records C b Y W
    ∀ name, tags name → ∀ b c, rc_count Q e o b → IntrinsicSum Q b b c →
      ∀ i j a h, rc_count Q e o i → IntrinsicSum Q i e j →
        rc_count Q e o a → IntrinsicSum Q a e h →
      ∀ C (L : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) M B Y Z V, L M → probe C M B →
        trail i a (fun F => C F ∧ B F) L Y b →
        trail i a (fun F => C F ∧ ¬ B F) L Z b →
        routes C B Y Z V → trail j h C L V c := by
  intro equal move stage level root tags blank named enlarge mix probe routes fresh
  intro flexible records trail
  intro name tag b c hb bb i j a h hi step ha next C L M B Y Z V u bit
  rintro ⟨U,left,l⟩ ⟨W,right,r⟩ answer
  have yes : Q e e ∨ ¬ Q e e := .inl ee
  have no : (¬ Q e e) ∨ ¬ (¬ Q e e) := .inr (fun n => n ee)
  obtain ⟨on,okOn,onAt⟩ := branch_fiber_extend Q (fun T => name T (Q e e))
    (fun A D x y eq => (tag.2 A D x y _ _ yes yes).mpr ⟨eq,Iff.rfl⟩)
  obtain ⟨off,okOff,offAt⟩ := branch_fiber_extend Q (fun T => name T (¬ Q e e))
    (fun A D x y eq => (tag.2 A D x y _ _ no no).mpr ⟨eq,Iff.rfl⟩)
  let choose := fun (p : Prop) (A D : X → X → Prop) x y => (p ∧ A x y) ∨ (¬ p ∧ D x y)
  let prev := fun F => choose (B F) (U F) (W F)
  let result := fun F => name (prev F) (B F)
  have prior (F : (X → X → Prop) → Prop) (v : C F) : level b Q (prev F) := by
    have gate := branch_gate X (B F) (B F) (U F) (W F) Q Q
    rcases bit.1 F v with y|n
    · exact branch_change Q e o b Q _ _ (l.1 F ⟨v,y⟩) (fun x z => (gate.1 y x z).symm)
    exact branch_change Q e o b Q _ _ (r.1 F ⟨v,n⟩) (fun x z => (gate.2.1 n x z).symm)
  have live (F : (X → X → Prop) → Prop) (v : C F) :=
    branch_last Q e o b Q _ (prior F v)
  refine ⟨result,?_,?_,?_⟩
  · have take := branch_fiber_post Q e o i a _ _ U left on okOn
    have leave := branch_fiber_post Q e o i a _ _ W right off okOff
    intro P stop add join ask
    refine ask i j a h C L M B _ _ result hi step ha next u bit
      (take P stop add join ask) (leave P stop add join ask) ?_
    intro F v
    have gate := branch_gate X (B F) (B F) (U F) (W F) Q Q
    constructor
    · intro y
      have liveU := branch_last Q e o b Q _ (l.1 F ⟨v,y⟩)
      have eq := (tag.2 _ _ (live F v) liveU _ _ (bit.1 F v) yes).mpr
        ⟨gate.1 y,fun _ => ee,fun _ => y⟩
      exact fun x z => (eq x z).trans (onAt _ liveU x z).symm
    intro n
    have liveW := branch_last Q e o b Q _ (r.1 F ⟨v,n⟩)
    have eq := (tag.2 _ _ (live F v) liveW _ _ (bit.1 F v) no).mpr
      ⟨gate.2.1 n,fun y _ => n y,fun bad => (bad ee).elim⟩
    exact fun x z => (eq x z).trans (offAt _ liveW x z).symm
  · intro F v
    exact (branch_root_level w b c hb bb Q _ _
      (tag.1 _ (live F v) _ (bit.1 F v))).mpr (prior F v)
  intro F G f g eq
  obtain ⟨xy,pq⟩ := (tag.2 _ _ (live F f) (live G g) _ _ (bit.1 F f) (bit.1 G g)).mp eq
  have gf := branch_gate X (B F) (B F) (U F) (W F) Q Q
  have gg := branch_gate X (B G) (B G) (U G) (W G) Q Q
  rcases bit.1 F f with y|n
  · have p := pq.mp y
    have out := l.2 F G ⟨f,y⟩ ⟨g,p⟩ (fun x z =>
      (gf.1 y x z).symm.trans ((xy x z).trans (gg.1 p x z)))
    exact fun x z => ((answer F f).1 y x z).trans ((out x z).trans ((answer G g).1 p x z).symm)
  have p := fun yesG => n (pq.mpr yesG)
  have out := r.2 F G ⟨f,n⟩ ⟨g,p⟩ (fun x z =>
    (gf.2.1 n x z).symm.trans ((xy x z).trans (gg.2.1 p x z)))
  exact fun x z => ((answer F f).2 n x z).trans ((out x z).trans ((answer G g).2 p x z).symm)

#print axioms branch_fiber_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
