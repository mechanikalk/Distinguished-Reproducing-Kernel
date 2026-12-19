import BranchWireBinary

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

/-- Count distinguishable signals on any indexed carrier. A supplied
    check may use its own record. Later checks must share a single record. -/
theorem branch_wire_cost (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let indexed := fun d (F : (X → X → Prop) → Prop) =>
      ∃ I : X → (X → X → Prop) → Prop,
        (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
        (∀ U, F U ↔ ∃ i, I i U) ∧
        ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
          ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
    let represented := fun (S : ((X → X → Prop) → Prop)) A => ∃ U, S U ∧ equal A U
    let carried := fun d R S (Y : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F, binary d R F → represented S (Y F)
    let possibleOn := fun d R S (P : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) =>
      ∃ Y, carried d R S Y ∧ P Y
    let reads := fun d R (M : (((X → X → Prop) → Prop) → X → X → Prop)) (B : ((X → X → Prop) → Prop) → Prop) =>
      (∀ F, binary d R F → B F ∨ ¬ B F) ∧
      ∀ F G, binary d R F → binary d R G → equal (M F) (M G) → (B F ↔ B G)
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let off := fun _ : X → X → Prop => ¬ Q e e
    let separates := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → equal (W off) (W F) → ¬ finds d R F
    let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
    let target := fun S i j u v =>
      ∃ x p, move S i x ∧ ap_value Q e o x j p ∧ ap_value Q e o u v p
    let forbid := fun d R (F : (X → X → Prop) → Prop) j =>
      level d R (target Q e j) ∧ ¬ F (target Q e j)
    let avoids := fun (B : X → Prop) U => ∀ j, B j → ¬ query Q e j U
    let checksAll := fun d m R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∃ check : (X → X → Prop) → (X → X → Prop) → Prop,
        ∀ F, binary d R F → ∀ T, equal (W F) T → ∀ U, level m R U →
          (check T U ↔ avoids (forbid d R F) U)
    let produces := fun d m R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∃ get : (X → X → Prop) → X → X → Prop,
        ∀ F, binary d R F → ∀ T, equal (W F) T →
          level m R (get T) ∧
          (finds m R (avoids (forbid d R F)) → avoids (forbid d R F) (get T))
    let accepts := fun d m R F => finds m R (avoids (forbid d R F))
    ∀ t n d m j b, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      IntrinsicSum Q d d m → IntrinsicSum Q d e j → rpow_at Q e o t d b →
      ∀ R, SameViews Q R →
        ∀ k S, rc_count Q e o k → indexed k S →
          (possibleOn d R S (fun W => reads d R W (accepts d m R)) ↔ ¬ ro_less Q e o k t) ∧
          (∀ U, level m R U →
            (possibleOn d R S (fun W => reads d R W (fun F => avoids (forbid d R F) U)) ↔
              ¬ ro_less Q e o k t)) ∧
          (possibleOn d R S (produces d m R) ↔ ¬ ro_less Q e o k d) ∧
          (possibleOn d R S (fun W => produces d m R W ∧ separates d R W) ↔
            ¬ ro_less Q e o k j) ∧
          (possibleOn d R S (checksAll d m R) ↔ ¬ ro_less Q e o k b) := by
  intro equal move stage level stable binary indexed represented carried possibleOn reads finds
  intro off separates query target forbid avoids checksAll produces accepts
  intro t n d m j b two power dd step count R r k S hk size
  have he : rc_count Q e o e :=
    rc_succ (rc_null am_refl) (((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1)
  have ht := rc_succ he two
  have hd := (branch_power_cancel w two power).1
  have hb := (branch_power_cancel w two count).1
  obtain ⟨read,prod,both,check⟩ := branch_wire_inherit Q e o ee d m R
  obtain ⟨a,u⟩ := branch_wire_binary w ee back face sq miss turn t n d m two power dd R r
  obtain ⟨one,tag,all⟩ :=
    branch_wire_upper w ee back face sq miss turn t n d m j b two power dd step count R r
  have need :=
    branch_wire_lower w ee back face sq miss turn t n d m j b two power dd step count R r
  have price := branch_wire_price w d R
  exact ⟨price t ht _ (read _) a k S hk size,fun U hit => price t ht _ (read _) (u U hit) k S hk size,
    price d hd _ prod ⟨one,fun l W hl fit out => ((need l W hl fit).1 out).1⟩ k S hk size,
    price j (rc_succ hd step) _ both
      ⟨tag,fun l W hl fit out => ((need l W hl fit).1 out.1).2 out.2⟩ k S hk size,
    price b hb _ check ⟨all,fun l W hl fit => (need l W hl fit).2⟩ k S hk size⟩

#print axioms branch_wire_cost
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
