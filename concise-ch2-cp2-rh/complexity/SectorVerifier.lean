import SectorTree

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X I J : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop} {e o f a b c m n : X}

variable {R : (I → X) → Prop} {V : (I → X) → X → Prop}

/-- A spare unit may be added to a budget without changing the tests. -/
theorem sector_spare {ports : (J → X → X) → Prop} {U : J → X → Prop}
    (tree : SectorTree Q e o L ports n U) (step : IntrinsicSum Q n e m) :
    SectorTree Q e o L ports m U := by
  refine tree (fun k F => ∀ h, IntrinsicSum Q k e h → SectorTree Q e o L ports h F)
    ?_ ?_ m step
  · exact fun _ _ count leaf _ s => sector_leaf (rc_succ count s) leaf
  intro _ h _ _ _ _ s port left right yes no _ t
  exact sector_node t port (left h s) (right h s) yes no

/-- Restrict any verifier to a fixed supplied row. A query of this row
    selects one subtree, so the resulting diagram uses only input ports. -/
theorem sector_slice (read : ∀ x, SectorHit L x ∨ ¬ SectorHit L x)
    (test : SectorTest Q e o L n V) (y : X) :
    SectorFind Q e o L n (fun x => V x y) := by
  refine test (fun k U => SectorFind Q e o L k (fun x => U x y)) ?_ ?_
  · rintro _ _ count (yes|no)
    · exact sector_leaf count (.inl (fun x _ => yes x y))
    exact sector_leaf count (.inr (fun x _ => no x y))
  rintro _ _ p A B U step (rfl|⟨i,rfl⟩) left right yes no
  · rcases read y with hit|miss
    · exact sector_congr (sector_spare left step) (fun x _ => yes x y hit)
    exact sector_congr (sector_spare right step) (fun x _ => no x y miss)
  exact sector_node (p:=fun (x : I → X) _ => x i) step ⟨i,rfl⟩ left right
    (fun x _ => yes x y) (fun x _ => no x y)

/-- Append a comparison at each leaf. Both positive and negative
    constructor outputs are compared with every candidate row. -/
theorem sector_compile (link : ∀ x, SectorHit L x ↔ SectorBit Q x)
    (find : SectorFind Q e o L n R) (step : IntrinsicSum Q n e m) :
    SectorTest Q e o L m (SectorGraph Q R) := by
  refine find (fun k U => ∀ h, IntrinsicSum Q k e h →
    SectorTest Q e o L h (SectorGraph Q (fun x => U x e))) ?_ ?_ m step
  · intro k U count leaf h s
    rcases leaf with all|none
    · refine sector_node (p:=fun _ y => y) (A:=fun _ _ => True) (B:=fun _ _ => False) s
        (.inl rfl) (sector_leaf count (.inl (fun _ _ => True.intro)))
        (sector_leaf count (.inr (fun _ _ t => t))) ?_ ?_
      · exact fun x _ hit => ⟨fun _ => True.intro,fun _ => ⟨fun _ => all x e,fun _ => (link _).mp hit⟩⟩
      exact fun x _ miss => ⟨fun eq => miss ((link _).mpr (eq.mpr (all x e))),False.elim⟩
    refine sector_node (p:=fun _ y => y) (A:=fun _ _ => False) (B:=fun _ _ => True) s
      (.inl rfl) (sector_leaf count (.inr (fun _ _ t => t)))
      (sector_leaf count (.inl (fun _ _ => True.intro))) ?_ ?_
    · exact fun x _ hit => ⟨fun eq => none x e (eq.mp ((link _).mp hit)),False.elim⟩
    exact fun x _ miss => ⟨fun _ => True.intro,fun _ =>
      ⟨fun t => (miss ((link _).mpr t)).elim,fun t => (none x e t).elim⟩⟩
  rintro _ h p A B U s ⟨i,rfl⟩ left right yes no _ t
  refine sector_node (p:=fun (x : I → X) _ => x i) t (.inr ⟨i,rfl⟩)
    (left h s) (right h s) ?_ ?_
  · exact fun x _ hit => ⟨fun eq => eq.trans (yes x e hit),fun eq => eq.trans (yes x e hit).symm⟩
  exact fun x _ miss => ⟨fun eq => eq.trans (no x e miss),fun eq => eq.trans (no x e miss).symm⟩

/-- A constructor emits an actual name, either the selected unit or the
    origin. Checking that name is only one instance of the graph law. -/
theorem sector_emit (read : ∀ x, SectorHit L x ∨ ¬ SectorHit L x)
    (onBit : SectorBit Q e) (offBit : ¬ SectorBit Q o)
    (find : SectorFind Q e o L n R) :
    ∀ x, ∃ y, (y = e ∨ y = o) ∧ SectorGraph Q R x y := by
  intro x
  rcases sector_decide read find x e with yes|no
  · exact ⟨e,.inl rfl,fun _ => yes,fun _ => onBit⟩
  exact ⟨o,.inr rfl,fun h => (offBit h).elim,fun h => (no h).elim⟩

#print axioms sector_spare
#print axioms sector_slice
#print axioms sector_compile
#print axioms sector_emit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
