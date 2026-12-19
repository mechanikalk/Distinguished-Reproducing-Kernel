import SectorVerifier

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

variable {V : (I → X) → X → Prop} {R : (I → X) → Prop}

/-- The inputs on which the two supplied witnesses give different answers. -/
def SectorDiff (e o : X) (V : (I → X) → X → Prop) (x : I → X) :=
  ¬ (V x e ↔ V x o)

theorem sector_flat {U : J → X → Prop} (leaf : (∀ x y, U x y) ∨ (∀ x y, ¬ U x y)) (x : J) (a b : X) :
    U x a ↔ U x b := by
  rcases leaf with yes|no
  · exact ⟨fun _ => yes _ _,fun _ => yes _ _⟩
  exact ⟨fun t => (no _ _ t).elim,fun t => (no _ _ t).elim⟩

/-- The budget is a count row, independent of the choice of name. -/
theorem sector_budget {ports : (J → X → X) → Prop} {U : J → X → Prop}
    (w : rw_marked Q e o f M D P) (tree : SectorTree Q e o L ports n U)
    (same : SameRow Q n m) : SectorTree Q e o L ports m U := by
  refine (tree (fun k T => SectorTree Q e o L ports k T ∧
    ∀ j, SameRow Q k j → SectorTree Q e o L ports j T) ?_ ?_).2 m same
  · exact fun _ _ count leaf =>
      ⟨sector_leaf count leaf,fun _ eq => sector_leaf (count_move w count eq) leaf⟩
  intro _ _ _ _ _ _ s port left right yes no
  exact ⟨sector_node s port left.1 right.1 yes no,fun _ eq =>
    sector_node ((ag_rows w am_refl am_refl eq).mp s) port left.1 right.1 yes no⟩

/-- Save one probe on the difference set. The invariant is local, so an
    inconsistent branch needs no hypothesis of reachability. -/
theorem sector_prune (w : rw_marked Q e o f M D P)
    (read : ∀ x, SectorHit L x ∨ ¬ SectorHit L x) (live : SectorHit L e)
    (hn : rc_count Q e o n) (test : SectorTest Q e o L m V) (step : IntrinsicSum Q n e m) :
    ∃ A, SectorFind Q e o L n A ∧ ∀ x, SectorDiff e o V x → (A x ↔ V x e) := by
  let inv := fun (h : X) (U : (I → X) → X → Prop) =>
    SectorTest Q e o L h U ∧ ∀ k, rc_count Q e o k → IntrinsicSum Q k e h →
      ∃ A, SectorFind Q e o L k A ∧ ∀ x, SectorDiff e o U x → (A x ↔ U x e)
  refine (test inv ?_ ?_).2 n hn step
  · intro h U count leaf
    refine ⟨sector_leaf count leaf,?_⟩
    intro k hk _
    exact ⟨fun _ => True,sector_leaf hk (.inl (fun _ _ => True.intro)),
      fun x diff => (diff (sector_flat leaf x e o)).elim⟩
  intro k h p A B U s port left right yes no
  refine ⟨sector_node s port left.1 right.1 yes no,?_⟩
  intro j hj jh
  have kj := rc_injective w s jh am_refl
  rcases port with rfl|⟨i,rfl⟩
  · -- The witness probe pays the unit being removed.
    exact ⟨fun x => A x e,sector_budget w (sector_slice read left.1 e) kj,
      fun x _ => (yes x e live).symm⟩
  -- An input probe remains. The saving must occur below it.
  rcases rc_cases hj with zero|⟨d,hd,dj⟩
  · have base := am_trans kj zero
    have constA := sector_constant w left.1 base
    have constB := sector_constant w right.1 base
    refine ⟨fun _ => True,sector_leaf hj (.inl (fun _ _ => True.intro)),?_⟩
    intro x diff
    apply False.elim
    apply diff
    rcases read (x i) with hit|miss
    · exact (yes x e hit).trans ((sector_flat constA x e o).trans (yes x o hit).symm)
    exact (no x e miss).trans ((sector_flat constB x e o).trans (no x o miss).symm)
  have dk := (ag_rows w am_refl am_refl (am_rev kj)).mp dj
  obtain ⟨F,lf,eqF⟩ := left.2 d hd dk
  obtain ⟨G,rg,eqG⟩ := right.2 d hd dk
  let T := fun x : I → X => (SectorHit L (x i) ∧ F x) ∨ (¬ SectorHit L (x i) ∧ G x)
  have hitT : ∀ x : I → X, SectorHit L (x i) → (T x ↔ F x) := by
    intro x hit
    exact ⟨fun t => (t.resolve_right (fun miss => miss.1 hit)).2,fun t => .inl ⟨hit,t⟩⟩
  have missT : ∀ x : I → X, ¬ SectorHit L (x i) → (T x ↔ G x) := by
    intro x miss
    exact ⟨fun t => (t.resolve_left (fun hit => miss hit.1)).2,fun t => .inr ⟨miss,t⟩⟩
  refine ⟨T,sector_node (p:=fun (x : I → X) _ => x i) dj ⟨i,rfl⟩ lf rg (fun x _ => hitT x) (fun x _ => missT x),?_⟩
  intro x diff
  rcases read (x i) with hit|miss
  · have sub : SectorDiff e o A x :=
      fun eq => diff ((yes x e hit).trans (eq.trans (yes x o hit).symm))
    exact (hitT x hit).trans ((eqF x sub).trans (yes x e hit).symm)
  have sub : SectorDiff e o B x :=
    fun eq => diff ((no x e miss).trans (eq.trans (no x o miss).symm))
  exact (missT x miss).trans ((eqG x sub).trans (no x e miss).symm)

#print axioms SectorDiff
#print axioms sector_flat
#print axioms sector_budget
#print axioms sector_prune
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
