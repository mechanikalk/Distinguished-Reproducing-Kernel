import RHFrameRebuild
import RHFrameRead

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


/-- Only the two tests below use a Nat-indexed exhaustion of the
    displayed names. Each stage restricts one ambient table.
    No admission or reconstruction of a finite subtable is postulated. -/
def FrameGrowth (Q : X → X → Prop) (K : X → X → X → Prop) (o : X) (M : X → X → Prop) :=
  ∃ (x y : Nat → X) (S : Nat → X → Prop),
    x 0 = o ∧ (∀ n, M (x n) (x (n+1))) ∧
    (∀ j n, x j = x n → j=n) ∧ (∀ j n, y j = y n → j=n) ∧
    (∀ j n, x j ≠ y n) ∧ (∀ j n, Q (x j) (y n) ↔ j=n+1) ∧
    (∀ n z, S n z ↔ ∃ j, j ≤ n ∧ (z=x j ∨ z=y j)) ∧
    ∀ n, (∀ z, S n z → S (n+1) z) ∧
      (∀ z, (S (n+1) z ∧ ¬ S n z) ↔ z=x (n+1) ∨ z=y (n+1)) ∧
      (∀ v w, S n v → S n w → ∀ t,
        ((S (n+1) v ∧ S (n+1) w ∧ K v w t) ↔ (S n v ∧ S n w ∧ K v w t))) ∧
      ¬ S n (x (n+1)) ∧ S n (y n) ∧ Q (x (n+1)) (y n) ∧
      ∃ t, K (x (n+1)) (y n) t

theorem frame_restrict (total : ∀ x y, ∃ t, K x y t ∧ ∀ z, K x y z → z=t)
    (grow : ∃ (x y : Nat → X) (S : Nat → X → Prop),
      x 0 = o ∧ (∀ n, M (x n) (x (n+1))) ∧
      (∀ j n, x j = x n → j=n) ∧ (∀ j n, y j = y n → j=n) ∧
      (∀ j n, x j ≠ y n) ∧ (∀ j n, Q (x j) (y n) ↔ j=n+1) ∧
      (∀ n z, S n z ↔ ∃ j, j ≤ n ∧ (z=x j ∨ z=y j)) ∧
      ∀ n, (∀ z, S n z → S (n+1) z) ∧
        (∀ z, (S (n+1) z ∧ ¬ S n z) ↔ z=x (n+1) ∨ z=y (n+1)) ∧
        (∀ v w, S n v → S n w →
          ((S (n+1) v ∧ S (n+1) w ∧ Q v w) ↔ (S n v ∧ S n w ∧ Q v w))) ∧
        ¬ S n (x (n+1)) ∧ S n (y n) ∧ Q (x (n+1)) (y n)) :
    FrameGrowth Q K o M := by
  obtain ⟨x,y,S,zero,move,inj,jny,dis,diag,s,step⟩ := grow
  refine ⟨x,y,S,zero,move,inj,jny,dis,diag,s,?_⟩
  intro n
  obtain ⟨inc,add,_,fresh,old,hit⟩ := step n
  obtain ⟨t,r,_⟩ := total (x (n+1)) (y n)
  exact ⟨inc,add,fun v w hv hw _ => ⟨fun h => ⟨hv,hw,h.2.2⟩,
    fun h => ⟨inc v hv,inc w hw,h.2.2⟩⟩,fresh,old,hit,t,r⟩

/-- Geometrical access and a separated, normalized, growing table
    still need the return requirement. No choice of mark repairs it. -/
theorem frame_missing_unit :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (M : X → X → Prop),
      FrameAccess Q e ∧ sgl_frame Q e o M ∧ FrameGrowth Q (ent_kernel Q e) o M ∧
      (∀ x y, ∃ t, ent_kernel Q e x y t ∧ ∀ z, ent_kernel Q e x y z → z=t) ∧
      (∃ k, Radial Q e k ∧ ∀ x y, Q x y ↔ ent_kernel Q e x y k) ∧
      (∀ a, FrameAccess Q a → ¬ FrameUnit Q a) ∧ ¬ Concise.ContactInput.datum Q := by
  obtain ⟨X,Q,e,o,M,fr,total,fibre,_,no,_,grow⟩ := sgl_failure
  exact ⟨X,Q,e,o,M,frame_access_iff.mpr ⟨o,M,fr⟩,fr,frame_restrict total grow,
    total,fibre,fun a acc unit => no (frame_unit_datum.mp ⟨a,acc,unit⟩),no⟩

#print axioms FrameGrowth
#print axioms frame_restrict
#print axioms frame_missing_unit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
