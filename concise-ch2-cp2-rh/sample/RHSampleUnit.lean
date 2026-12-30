import RHSampleCycle

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}


/-- One positive test suffices for exchange. When one order ends
    at e, require only that the other contacts e. Lift preimages
    of e and propagate that single contact through the table. -/
theorem sample_order (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (ee : Q e e) :
    hs_pair_order Q ↔ ∀ a b x u w z, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e := by
  have axis := normalize_axis sym p ee
  constructor
  · intro comm a b x u w z ea eb xu ue xw wz
    obtain ⟨_,g⟩ := incidence_extend sym ee axis ea
    obtain ⟨_,h⟩ := incidence_extend sym ee axis eb
    have same := comm (repeat_paired.mp (incidence_return.mp g))
      (repeat_paired.mp (incidence_return.mp h)) xu ue xw wz
    exact (same e).mp ee
  intro check H G A B y i j l m pair other yi ij yl lm
  obtain ⟨a,ea⟩ := pair.1.1 e
  obtain ⟨b,eb⟩ := other.1.1 e
  obtain ⟨u,ue⟩ := other.1.2.1 e
  obtain ⟨x,xu⟩ := pair.1.2.1 u
  obtain ⟨w,xw⟩ := other.1.1 x
  obtain ⟨z,wz⟩ := pair.1.1 w
  have cover := echo_cover sym p ee
  have left := repeat_paired.mpr pair
  have right := repeat_paired.mpr other
  have ze := check a b x u w z (incidence_lift left ea ea (cover e))
    (incidence_lift right eb eb (cover e)) (incidence_lift left ea xu (cover x))
    (incidence_lift right eb ue (cover u)) (incidence_lift right eb xw (cover x))
    (incidence_lift left ea wz (cover w))
  exact diag_pin sym p (sc_join pair other) (sc_join other pair)
    ⟨u,xu,ue⟩ ⟨w,xw,wz⟩ ee ze ⟨i,yi,ij⟩ ⟨l,yl,lm⟩

/-- Recover all exact changes and returned representatives before
    using a common reading or the law of intersection readings. -/
theorem sample_return (ee : Q e e) (xi : Q x i) (miss : ¬ Q x x)
    (read : ∀ k t x, Q k t → ∃ v, Contact.A Q k v ∧ Contact.Agree Q k x v ∧ (Q k x → Q v k))
    (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧ KeepsShared Q a k)
    (check : ∀ a b x u w z, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e) :
    (∀ k t x, Q k t → ∃ v, ReturnedCell Q k x v) ∧
    ∀ a v j, Q a j → KeepsShared Q a v → ExactChange Q a v := by
  have sym := sample_symmetric read
  have p := sample_normal read gap xi miss
  have comm : hs_pair_order Q := (sample_order sym p ee).mpr check
  refine ⟨?_,fun _ _ _ aj => exact_upgrade sym p comm aj⟩
  intro k t y kt
  obtain ⟨v,kv,same,_⟩ := read k t y kt
  exact ⟨v,exact_restore sym p comm kt kv same⟩

/-- All three tests are necessary. In the disjoint case ask
    for the first step alone and forget the exact column. -/
theorem sample_needed (ee : Q e e) (cells : ∀ k t x, Q k t → ∃ v, ReturnedCell Q k x v) :
    (∀ k t x, Q k t → ∃ v, Contact.A Q k v ∧ Contact.Agree Q k x v ∧ (Q k x → Q v k)) ∧
    (∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧ KeepsShared Q a k) ∧
    (∀ a b x u w z, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e) := by
  obtain ⟨r,comm,project⟩ := (exact_cells ee).mp cells
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  refine ⟨?_,?_,(sample_order sym p ee).mp comm⟩
  · intro k t x kt
    obtain ⟨v,kv,same⟩ := project k x
    exact ⟨v,kv,same,fun kx => (same k (.inl am_refl)).mp (sym _ _ kx)⟩
  intro k y t s kt ys off
  obtain ⟨a,h,ya,_⟩ := echo_path sym p kt (.inr off) ys
  exact ⟨a,ya,h⟩

#print axioms sample_order
#print axioms sample_return
#print axioms sample_needed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
