import BranchRepeatIndex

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

/-- A single group of inputs with a common output determines
    the number of two-sided returns without naming the probes or the route. -/
theorem branch_repeat_intrinsic (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let tie := fun S U => ReadThrough Q U (ReadThrough Q S U)
    let cycles := fun h (J : (X → X → Prop) → X → X → Prop) =>
      ∀ P : X → ((X → X → Prop) → X → X → Prop) → Prop,
        (∀ i, SameRow Q i o → P i (fun U => U)) →
        (∀ i A S, SameViews Q S → P i A → P i (fun U => ReadThrough Q S (A U))) →
        (∀ i j A S, rc_count Q e o i → IntrinsicSum Q i e j → SameViews Q S →
          P i A → P j (fun U => tie S (A U))) → P h J
    let merged := fun (J : (X → X → Prop) → X → X → Prop) U V =>
      named V ∧ equal (J U) (J V)
    ∀ t, IntrinsicSum Q e e t → ∀ n h J G, cycles n J → cycles h G →
      ∀ U, SameViews Q U → (∀ V, merged J U V ↔ merged G U V) → SameRow Q n h := by
  intro equal blank named tie cycles merged
  intro t two n h J G left right U u same
  have ht := an_sum_axis w am_unit am_unit two
  have hn := (branch_repeat_normal w ee t two n J left).1
  have hh := (branch_repeat_normal w ee t two h G right).1
  obtain ⟨d,_,power,_⟩ := rpow_total w ht hn
  obtain ⟨m,_,size,_⟩ := rpow_total w ht hh
  have hd := (branch_power_cancel w two power).1
  have hm := (branch_power_cancel w two size).1
  have a := branch_repeat_index w ee t n d two power J left U u
  have b := branch_repeat_index w ee t h m two size G right U u
  rcases ro_total w (rc_self w hn) (rc_self w hh) with eq|low|high
  · exact eq
  · exact (branch_size_mono w m d hm hd _ _ b a (fun V => (same V).mpr)
      ((branch_depth_order w t n d h m two power size).mp low)).elim
  exact (branch_size_mono w d m hd hm _ _ a b (fun V => (same V).mp)
    ((branch_depth_order w t h m n d two size power).mp high)).elim

#print axioms branch_repeat_intrinsic
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
