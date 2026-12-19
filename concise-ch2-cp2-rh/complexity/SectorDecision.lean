import SectorChoice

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

variable {A B : (I → X) → Prop} {V : (I → X) → X → Prop}

/-- Run the second diagram after a negative leaf of the first. The
    common budget is obtained by addition on the recovered axis. -/
theorem sector_union (w : rw_marked Q e o f M D P)
    (left : SectorFind Q e o L a A) (right : SectorFind Q e o L b B)
    (sum : IntrinsicSum Q b a c) : SectorFind Q e o L c (fun x => A x ∨ B x) := by
  refine left (fun k U => rc_count Q e o k ∧ ∀ h, IntrinsicSum Q b k h →
    SectorFind Q e o L h (fun x => U x e ∨ B x)) ?_ ?_ |>.2 c sum
  · intro k U hk leaf
    refine ⟨hk,?_⟩
    intro h bh
    have count := sector_count right
    rcases leaf with yes|no
    · exact sector_leaf (count_add w count hk bh) (.inl (fun x _ => .inl (yes x e)))
    have spare : SectorFind Q e o L h B := by
      refine rc_induct hk (fun k => ∀ h, IntrinsicSum Q b k h →
        SectorFind Q e o L h B) ?_ ?_ h bh
      · exact fun _ zero _ s => sector_budget w right ((rc_add_zero w zero).mp s)
      intro i j _ ih s t bt
      obtain ⟨d,bd⟩ := (an_group w).reversible.toProbeSum.total b i
      exact sector_spare (ih d bd) ((rc_add_step w s bd).mp bt)
    exact sector_congr spare (fun x _ => ⟨fun h => h.resolve_left (no x e),Or.inr⟩)
  rintro k j p F G U s ⟨i,rfl⟩ l r yes no
  refine ⟨rc_succ l.1 s,?_⟩
  intro h bh
  obtain ⟨d,bd⟩ := (an_group w).reversible.toProbeSum.total b k
  refine sector_node (p:=fun (x : I → X) _ => x i) ((rc_add_step w s bd).mp bh)
    ⟨i,rfl⟩ (l.2 d bd) (r.2 d bd) ?_ ?_
  · intro x _ hit
    exact ⟨fun u => u.imp_left (yes x e hit).mp,fun u => u.imp_left (yes x e hit).mpr⟩
  intro x _ miss
  exact ⟨fun u => u.imp_left (no x e miss).mp,fun u => u.imp_left (no x e miss).mpr⟩

/-- Existential projection for an arbitrary verifier, including no
    instances and nonunique witnesses. The two representatives come
    from the selected solution and need no supplied completeness law. -/
theorem sector_exists (w : rw_marked Q e o f M D P)
    (read : ∀ x, SectorHit L x ∨ ¬ SectorHit L x)
    (live : SectorHit L e) (blank : ¬ SectorHit L o)
    (test : SectorTest Q e o L n V) (sum : IntrinsicSum Q n n m) :
    SectorFind Q e o L m (fun x => ∃ y, V x y) := by
  refine sector_congr (sector_union w (sector_slice read test e) (sector_slice read test o) sum) ?_
  intro x _
  constructor
  · rintro ⟨y,hy⟩
    rcases read y with hit|miss
    · exact .inl ((sector_fibre read test x y e ⟨fun _ => live,fun _ => hit⟩).mp hy)
    exact .inr ((sector_fibre read test x y o
      ⟨fun h => (miss h).elim,fun h => (blank h).elim⟩).mp hy)
  rintro (yes|no)
  · exact ⟨e,yes⟩
  exact ⟨o,no⟩

/-- A decision task uses a positive witness only on yes instances.
    Unlike the functional graph, it has no accepting name on no inputs. -/
theorem sector_certify (link : ∀ x, SectorHit L x ↔ SectorBit Q x)
    (onBit : SectorBit Q e) (offBit : ¬ SectorBit Q o)
    (find : SectorFind Q e o L n A) (step : IntrinsicSum Q n e m) :
    SectorTest Q e o L m (fun x y => A x ∧ SectorBit Q y) := by
  refine sector_two_slices ((link e).mpr onBit) (fun h => offBit ((link o).mp h)) step ?_ ?_ ?_
  · intro x a b same
    have eq := ((link a).symm.trans same).trans (link b)
    exact ⟨fun h => ⟨h.1,eq.mp h.2⟩,fun h => ⟨h.1,eq.mpr h.2⟩⟩
  · exact sector_congr find (fun _ _ => ⟨fun h => h.1,fun h => ⟨h,onBit⟩⟩)
  exact sector_leaf (sector_count find) (.inr (fun _ _ h => offBit h.2))

#print axioms sector_union
#print axioms sector_exists
#print axioms sector_certify
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
