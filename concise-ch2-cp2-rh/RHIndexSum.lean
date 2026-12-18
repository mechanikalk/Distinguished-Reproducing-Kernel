import RHProjectorReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool} {A B C E F G U V W Z : X × X}
variable {R S : (X × X) → (X × X) → Prop} {T : X → X → Prop}

variable {ι κ : Type} {I : ι → Prop} {J : κ → Prop}
variable {H : (ι → X → Prop) → X → Prop} {G' : (κ → X → Prop) → X → Prop}
variable {u' v' : ι → X → Prop} {α β : ι}

/-- Insert an index and add its entry on the recovered axis. -/
def SumNext (Q : X → X → Prop) {ι : Type} (H : (ι → X → Prop) → X → Prop)
    (i : ι) (u : ι → X → Prop) (x : X) :=
  ∃ a b, H u a ∧ u i b ∧ IntrinsicSum Q a b x

/-- An enumeration without repetition carries its own summation rule.
    Empty packets and arbitrary index types are allowed. -/
def IndexSum (Q : X → X → Prop) (o : X) {ι : Type} (I : ι → Prop)
    (H : (ι → X → Prop) → X → Prop) :=
  ∀ C : (ι → Prop) → ((ι → X → Prop) → X → Prop) → Prop,
    C (fun _ => False) (fun _ x => x = o) →
    (∀ S F i, C S F → ¬ S i → C (fun j => S j ∨ j = i) (SumNext Q F i)) →
    C I H

theorem index_empty : IndexSum Q o (ι:=ι) (fun _ => False) (fun _ x => x = o) :=
  fun _ start _ => start

theorem index_next (sum : IndexSum Q o I H) (outside : ¬ I α) :
    IndexSum Q o (fun j => I j ∨ j = α) (SumNext Q H α) :=
  fun _ start step => step _ _ _ (sum _ start step) outside

theorem index_total (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (s : ∀ i, I i → ∃ a, u' i a) : ∃ a, H u' a := by
  refine sum (fun S F => (∀ i, S i → ∃ a, u' i a) → ∃ a, F u' a)
    (fun _ => ⟨o,rfl⟩) ?_ s
  intro S F i ih _ all
  obtain ⟨a,ha⟩ := ih (fun j hj => all j (.inl hj))
  obtain ⟨b,hb⟩ := all i (.inr rfl)
  obtain ⟨c,ab⟩ := (an_group w).reversible.toProbeSum.total a b
  exact ⟨c,a,b,ha,hb,ab⟩

theorem index_axis (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (axis : ∀ i a, I i → u' i a → Aligned Q e a) (h : H u' x) : Aligned Q e x := by
  refine sum (fun S F => (∀ i a, S i → u' i a → Aligned Q e a) →
    ∀ a, F u' a → Aligned Q e a) ?_ ?_ axis x h
  · intro _ a ha
    cases ha
    exact am_null w
  rintro S F i ih _ all c ⟨a,b,ha,hb,ab⟩
  exact an_sum_axis w (ih (fun j r hj => all j r (.inl hj)) a ha) (all i b (.inr rfl) hb) ab

theorem index_single (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (single : ∀ i a b, I i → u' i a → u' i b → SameRow Q a b)
    (h : H u' x) (g : H u' y) : SameRow Q x y := by
  refine sum (fun S F => (∀ i a b, S i → u' i a → u' i b → SameRow Q a b) →
    ∀ x y, F u' x → F u' y → SameRow Q x y) ?_ ?_ single x y h g
  · intro _ a b ha hb
    cases ha
    cases hb
    exact am_refl
  rintro S F i ih _ all x y ⟨a,b,ha,hb,ab⟩ ⟨c,d,hc,hd,cd⟩
  have ac := ih (fun j p q hj => all j p q (.inl hj)) _ _ ha hc
  exact (an_group w).single ((ag_rows w ac (all i b d (.inr rfl) hb hd) am_refl).mp ab) cd

theorem index_map (sum : IndexSum Q o I H) (h : H u' x)
    (step : ∀ i a, I i → u' i a → v' i a) : H v' x := by
  refine sum (fun S F => (∀ i a, S i → u' i a → v' i a) → ∀ x, F u' x → F v' x)
    (fun _ _ r => r) ?_ step x h
  rintro S F i ih _ all x ⟨a,b,ha,hb,ab⟩
  exact ⟨a,b,ih (fun j y hj => all j y (.inl hj)) _ ha,all i b (.inr rfl) hb,ab⟩

theorem index_mul (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e) (sum : IndexSum Q o I H)
    (h : H u' x) (ax : am_mul Q e o a x y)
    (step : ∀ i b c, I i → u' i b → am_mul Q e o a b c → v' i c) : H v' y := by
  refine sum (fun S F => (∀ i b c, S i → u' i b → am_mul Q e o a b c → v' i c) →
    ∀ r t, F u' r → am_mul Q e o a r t → F v' t) ?_ ?_ step x y h ax
  · intro _ r t hr at'
    cases hr
    exact pin (rw_exact pin (am_null w)) ((am_zero w at').mpr (.inr am_refl))
  rintro S F i ih _ all r t ⟨b,c,hb,hc,bc⟩ at'
  obtain ⟨j,aj,_⟩ := am_total w (ad_axis w ax) b
  obtain ⟨k,ak,_⟩ := am_total w (ad_axis w ax) c
  exact ⟨j,k,ih (fun l p q hl => all l p q (.inl hl)) b j hb aj,
    all i c k (.inr rfl) hc ak,ag_distrib w bc aj ak at'⟩

#print axioms SumNext
#print axioms IndexSum
#print axioms index_empty
#print axioms index_next
#print axioms index_total
#print axioms index_axis
#print axioms index_single
#print axioms index_map
#print axioms index_mul
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
