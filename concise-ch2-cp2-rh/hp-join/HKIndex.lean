import HKRead

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b : X}
variable {α β γ : Type} {I₁ : α → Prop} {I₂ : β → Prop}
variable {F₁ : (α → X → Prop) → X → Prop} {F₂ : (β → X → Prop) → X → Prop}

/-- The two selectors separate the copies even when the underlying
    positions coincide. Each unused coordinate holds a marked position. -/
def HKLeft {X α β : Type} (j₂ : β) (i : α) : (X → X → X) × α × β :=
  ((fun x _ => x),i,j₂)

def HKRight {X α β : Type} (j₁ : α) (j : β) : (X → X → X) × α × β :=
  ((fun _ y => y),j₁,j)

/-- The last addition in a nonempty sum admits any name of the total. -/
theorem hk_index_move (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I₁ F₁)
    {j : α} (hj : I₁ j) {u : α → X → Prop} (val : F₁ u a) (ab : SameRow Q a b) :
    F₁ u b := by
  refine idx (fun I F => I j → F u a → F u b) (fun bad => bad.elim) ?_ hj val
  rintro _ _ _ _ _ _ ⟨x,y,prev,last,add⟩
  exact ⟨x,y,prev,last,(ag_rows w am_refl am_refl ab).mp add⟩

/-- Relabel an enumeration by an injection. The summands are read
    directly at their new positions, with the original total. -/
theorem hk_relabel (idx : IndexSum Q o I₁ F₁) (l : α → γ)
    (inj : ∀ i j, l i = l j → i = j) :
    ∃ J : γ → Prop, IndexSum Q o J (fun u t => F₁ (fun i => u (l i)) t) ∧
      ∀ j, J j ↔ ∃ i, I₁ i ∧ j = l i := by
  refine idx (fun S G => ∃ J : γ → Prop,
    IndexSum Q o J (fun u t => G (fun i => u (l i)) t) ∧
    ∀ j, J j ↔ ∃ i, S i ∧ j = l i) ?_ ?_
  · refine ⟨_,index_empty,?_⟩
    intro j
    constructor
    · exact fun bad => bad.elim
    rintro ⟨_,bad,_⟩
    exact bad
  rintro S G i ⟨J,prev,cover⟩ out
  have fresh : ¬ J (l i) := by
    intro h
    obtain ⟨k,hk,eq⟩ := (cover _).mp h
    have ik := inj i k eq
    cases ik
    exact out hk
  refine ⟨_,index_next prev fresh,?_⟩
  intro j
  constructor
  · rintro (old|eq)
    · obtain ⟨k,hk,jk⟩ := (cover j).mp old
      exact ⟨k,.inl hk,jk⟩
    exact ⟨i,.inr rfl,eq⟩
  rintro ⟨k,hk,jk⟩
  rcases hk with old|eq
  · exact .inl ((cover j).mpr ⟨k,old,jk⟩)
  cases eq
  exact .inr jk

/-- Append every position of a disjoint enumeration. Reassociation
    in either direction keeps the name of the final reading. -/
theorem hk_append_index (w : rw_marked Q e o f M D P)
    {I J : γ → Prop} {F G : (γ → X → Prop) → X → Prop}
    (left : IndexSum Q o I F) (right : IndexSum Q o J G)
    {j : γ} (hj : I j) (apart : ∀ i, I i → ¬ J i) :
    ∃ (S : γ → Prop) (H : (γ → X → Prop) → X → Prop), IndexSum Q o S H ∧
      (∀ i, S i ↔ I i ∨ J i) ∧
      ∀ u t, H u t ↔ ∃ a b, F u a ∧ G u b ∧ IntrinsicSum Q a b t := by
  refine right (fun A B => (∀ i, I i → ¬ A i) →
    ∃ (S : γ → Prop) (H : (γ → X → Prop) → X → Prop), IndexSum Q o S H ∧
      (∀ i, S i ↔ I i ∨ A i) ∧
      ∀ u t, H u t ↔ ∃ a b, F u a ∧ B u b ∧ IntrinsicSum Q a b t) ?_ ?_ apart
  · intro _
    refine ⟨I,F,left,fun _ => ⟨Or.inl,fun h => h.elim id (fun bad => bad.elim)⟩,?_⟩
    intro u t
    constructor
    · exact fun val => ⟨t,o,val,rfl,(rc_add_zero w am_refl).mpr am_refl⟩
    rintro ⟨a,b,ha,hb,add⟩
    change b = o at hb
    cases hb
    exact hk_index_move w left hj ha ((rc_add_zero w am_refl).mp add)
  intro A B i ih fresh sep
  obtain ⟨S,H,prev,cover,read⟩ := ih (fun k hk old => sep k hk (.inl old))
  have out : ¬ S i := fun h =>
    ((cover i).mp h).elim (fun hi => sep i hi (.inr rfl)) fresh
  refine ⟨_,_,index_next prev out,?_,?_⟩
  · intro k
    constructor
    · rintro (old|eq)
      · exact ((cover k).mp old).imp_right Or.inl
      exact .inr (.inr eq)
    rintro (h|h)
    · exact .inl ((cover k).mpr (.inl h))
    exact h.imp_left (fun old => (cover k).mpr (.inr old))
  intro u t
  have plus := (an_group w).reversible.toProbeSum.total
  constructor
  · rintro ⟨x,c,hx,hc,xc⟩
    obtain ⟨a,b,ha,hb,ab⟩ := (read u x).mp hx
    obtain ⟨y,bc⟩ := plus b c
    exact ⟨a,y,ha,⟨b,c,hb,hc,bc⟩,az_rotate w ab bc xc⟩
  rintro ⟨a,y,ha,⟨b,c,hb,hc,bc⟩,ay⟩
  obtain ⟨x,ab⟩ := plus a b
  exact ⟨x,c,(read u x).mpr ⟨a,b,ha,hb,ab⟩,hc,defect_assoc w ab bc ay⟩

/-- Both marked strings retain their positions and all their readings
    in a common enumeration. Evaluation at the unit and the blank
    prevents an occurrence on the left from also occurring on the right. -/
theorem hk_index (w : rw_marked Q e o f M D P)
    (idx₁ : IndexSum Q o I₁ F₁) (idx₂ : IndexSum Q o I₂ F₂)
    {j₁ : α} {j₂ : β} (hj₁ : I₁ j₁) (_hj₂ : I₂ j₂) :
    ∃ (J : ((X → X → X) × α × β) → Prop)
      (H : (((X → X → X) × α × β) → X → Prop) → X → Prop),
      IndexSum Q o J H ∧
      (∀ j, J j ↔ (∃ i, I₁ i ∧ j = HKLeft j₂ i) ∨ (∃ i, I₂ i ∧ j = HKRight j₁ i)) ∧
      ∀ u t, H u t ↔ ∃ a b, F₁ (fun i => u (HKLeft j₂ i)) a ∧
        F₂ (fun i => u (HKRight j₁ i)) b ∧ IntrinsicSum Q a b t := by
  let γ := (X → X → X) × α × β
  have fst : ∀ x y : γ, x = y → x.2.1 = y.2.1 := by
    intro x y h
    cases h
    exact rfl
  have snd : ∀ x y : γ, x = y → x.2.2 = y.2.2 := by
    intro x y h
    cases h
    exact rfl
  have test : ∀ x y : γ, x = y → SameRow Q (x.1 e o) (y.1 e o) := by
    intro x y h
    cases h
    exact am_refl
  obtain ⟨I,left,lo⟩ := hk_relabel idx₁ (HKLeft (X:=X) j₂) (fun _ _ => fst _ _)
  obtain ⟨J,right,hi⟩ := hk_relabel idx₂ (HKRight (X:=X) j₁) (fun _ _ => snd _ _)
  have apart : ∀ i, I i → ¬ J i := by
    intro i il ir
    obtain ⟨l,_,eq⟩ := (lo i).mp il
    obtain ⟨r,_,eq'⟩ := (hi i).mp ir
    exact am_one_live w (am_trans (am_rev (test _ _ eq)) (test _ _ eq'))
  obtain ⟨S,H,idx,cover,read⟩ := hk_append_index w left right
    ((lo _).mpr ⟨j₁,hj₁,rfl⟩) apart
  refine ⟨S,H,idx,?_,read⟩
  intro j
  exact (cover j).trans ⟨fun h => h.imp (lo j).mp (hi j).mp,
    fun h => h.imp (lo j).mpr (hi j).mpr⟩

#print axioms HKLeft
#print axioms HKRight
#print axioms hk_index_move
#print axioms hk_relabel
#print axioms hk_append_index
#print axioms hk_index
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
