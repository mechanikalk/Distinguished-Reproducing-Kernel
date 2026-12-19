import SectorScale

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

/-- Transfer a low bound through one additional edge. -/
theorem sector_increment {S T : X → X → Prop} (w : rw_marked Q e o f M D P)
    (map : ∀ n a b, S n a → IntrinsicSum Q a e b → T n b)
    (low : SectorLow Q e o S) : SectorLow Q e o T := by
  obtain ⟨F,poly,all⟩ := low
  have one : SectorPoly Q e o (fun _ b => SameRow Q e b) :=
    fun _ const _ _ _ => const e (count_one w)
  refine ⟨_,sector_add_poly poly one,?_⟩
  intro n hn
  obtain ⟨a,ha,tree⟩ := all n hn
  obtain ⟨b,s⟩ := (an_group w).reversible.toProbeSum.total a e
  exact ⟨b,⟨a,e,ha,am_refl,s⟩,map n a b tree s⟩

/-- Decide the two one-reading questions separately. Existential
    projection uses two copies of a bound. Functional verification has
    the tighter one-unit shift proved by sector_exact. -/
theorem sector_classes (w : rw_marked Q e o f M D P)
    (read : ∀ x, SectorHit L x ∨ ¬ SectorHit L x)
    (link : ∀ x, SectorHit L x ↔ SectorBit Q x)
    (onBit : SectorBit Q e) (offBit : ¬ SectorBit Q o)
    (R : X → (I → X) → Prop) :
    (SectorP Q e o L R ↔ SectorNP₁ Q e o L R) ∧
    (SectorP Q e o L R ↔ SectorGraphLow Q e o L R) := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · apply sector_increment w
    intro n a b find step
    refine ⟨_,sector_certify link onBit offBit find step,?_⟩
    exact fun x => ⟨fun h => ⟨e,h,onBit⟩,fun ⟨_,h,_⟩ => h⟩
  · rintro ⟨F,poly,all⟩
    refine ⟨_,sector_add_poly poly poly,?_⟩
    intro n hn
    obtain ⟨a,ha,V,test,eq⟩ := all n hn
    obtain ⟨b,s⟩ := (an_group w).reversible.toProbeSum.total a a
    have tree := sector_exists w read ((link e).mpr onBit) (fun h => offBit ((link o).mp h)) test s
    exact ⟨b,⟨a,a,ha,ha,s⟩,sector_congr tree (fun x _ => eq x)⟩
  · exact sector_increment w (fun _ _ _ find step => sector_compile link find step)
  rintro ⟨F,poly,all⟩
  refine ⟨F,poly,?_⟩
  intro n hn
  obtain ⟨a,ha,test⟩ := all n hn
  exact ⟨a,ha,sector_project read onBit test⟩

/-- A nonconstant family. At size n the queried port is n itself.
    A zero-budget diagram fails and the graph needs exactly two probes. -/
theorem sector_example (w : rw_marked Q e o f M D P)
    (read : ∀ x, SectorHit L x ∨ ¬ SectorHit L x)
    (link : ∀ x, SectorHit L x ↔ SectorBit Q x)
    (onBit : SectorBit Q e) (offBit : ¬ SectorBit Q o) :
    let R := fun n (x : X → X) => SectorBit Q (x n)
    SectorP Q e o L R ∧ SectorNP₁ Q e o L R ∧ SectorGraphLow Q e o L R ∧
    ∃ t, IntrinsicSum Q e e t ∧ ∀ n, SectorFind Q e o L e (R n) ∧
      ¬ SectorFind Q e o L o (R n) ∧ SectorTest Q e o L t (SectorGraph Q (R n)) ∧
      ¬ SectorTest Q e o L e (SectorGraph Q (R n)) := by
  intro R
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have count : rc_count Q e o o := rc_null am_refl
  have tree : ∀ n, SectorFind Q e o L e (R n) := by
    intro n
    refine sector_node (p:=fun (x : X → X) _ => x n) (A:=fun _ _ => True)
      (B:=fun _ _ => False) (zero e).1 ⟨n,rfl⟩
      (sector_leaf count (.inl (fun _ _ => True.intro)))
      (sector_leaf count (.inr (fun _ _ h => h))) ?_ ?_
    · exact fun x _ h => ⟨fun _ => True.intro,fun _ => (link _).mp h⟩
    exact fun x _ h => ⟨fun t => h ((link _).mpr t),False.elim⟩
  have low : SectorP Q e o L R :=
    ⟨fun _ b => SameRow Q e b,fun _ const _ _ _ => const e (count_one w),
      fun n _ => ⟨e,am_refl,tree n⟩⟩
  obtain ⟨forward,graph⟩ := sector_classes w read link onBit offBit R
  obtain ⟨t,two⟩ := (an_group w).reversible.toProbeSum.total e e
  refine ⟨low,forward.mp low,graph.mp low,t,two,?_⟩
  intro n
  have sharp : ¬ SectorFind Q e o L o (R n) := by
    intro trivial
    rcases sector_constant w trivial am_refl with all|none
    · exact offBit (all (fun _ => o) o)
    exact none (fun _ => e) e onBit
  exact ⟨tree n,sharp,sector_compile link (tree n) two,
    fun h => sharp ((sector_exact w read link onBit offBit count (zero e).1).mpr h)⟩

#print axioms sector_increment
#print axioms sector_classes
#print axioms sector_example
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
