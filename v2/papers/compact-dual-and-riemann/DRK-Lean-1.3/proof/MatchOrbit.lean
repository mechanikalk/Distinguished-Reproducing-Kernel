import MatchTest

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 14000

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q R M D P M' D' P' : X → X → Prop}
variable {K L K' L' : X → X → X → Prop} {e o f i p g : X}

/-- On the selected pair, the two diagonals alone suffice. For a shared
output, there is a match in the ball. Every other witness with that
partner diagonal lies on its orbit and therefore in the same ball. -/
theorem match_diagonal (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (U : X → Prop) (v : X) :
    MatchedRows Q e o K L U v ↔ ∃ x d, U x ∧ K x x d ∧ L v v d := by
  refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
  obtain ⟨x,d,ux,xd,vd⟩ := h
  obtain ⟨u,⟨⟨m,um,lt⟩,_⟩,ud⟩ := thermal_matched_row w kc lp ux xd
  exact ⟨m,(shell_orbit (y:=v) w kc lp um).1.mp (.inr ⟨d,ud,vd⟩),lt⟩

/-- The whole group operates on the match, with the input kept fixed.
Closure here is under every partner symmetry. -/
def MatchOrbitLaw (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  (∀ U v, MatchedRows Q e o K L U v ↔ ∃ x d, U x ∧ K x x d ∧ L v v d) ∧
  ∀ x, let S := MatchedRows Q e o K L (SameRow Q x)
       (∃ u, S u) ∧
       (∀ u, S u → ∀ v, S v ↔ ∃ A, TableAction L A ∧ A u v) ∧
       ∀ B : X → Prop, (∃ u, B u) → (∀ u, B u → S u) →
         (∀ A, TableAction L A → ∀ u v, A u v → B u → B v) →
           ∀ v, B v ↔ S v

theorem match_orbit_law (w : rw_marked Q e o f M D P) (s : rax_solution Q e K L)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    MatchOrbitLaw Q e o K L := by
  have diag := match_diagonal w kc lp
  refine ⟨diag,?_⟩
  intro x S
  obtain ⟨d,xd,_⟩ := (compact_entries w kc).2.2 x
  obtain ⟨a,ma,_⟩ := thermal_matched_row (U':=SameRow Q x) w kc lp am_refl xd
  have single : ∀ u, S u ↔ L u u d := by
    intro u
    constructor
    · rintro ⟨_,y,b,xy,yb,ub⟩
      have xb := (kc _ _ _).mpr ((ac_move w (am_rev xy) (am_rev xy) am_refl).1
        ((kc _ _ _).mp yb))
      have bd := (compact_entries w kc).2.1 x x b d xb xd
      exact (lp _ _ _).mpr ((ac_move w am_refl am_refl bd).2 ((lp _ _ _).mp ub))
    exact fun ud => (diag _ _).mpr ⟨x,d,am_refl,xd,ud⟩
  have orbit : ∀ u, S u → ∀ v, S v ↔ ∃ A, TableAction L A ∧ A u v := by
    intro u hu v
    obtain ⟨m,um,_⟩ := hu.1
    obtain ⟨equal,act,keep⟩ := shell_orbit (y:=v) w kc lp um
    have ud := (single u).mp hu
    constructor
    · intro hv
      obtain ⟨A,_,la,uv⟩ := act.mp (equal.mp (.inr ⟨d,ud,(single v).mp hv⟩))
      exact ⟨A,la,uv⟩
    rintro ⟨A,la,uv⟩
    exact (single v).mpr (((keep ⟨A,(hs_same_group s A).2.mpr la,la,uv⟩).2 d).mp ud)
  refine ⟨⟨a,ma⟩,orbit,?_⟩
  rintro B ⟨u,bu⟩ sub closed v
  refine ⟨sub v,?_⟩
  intro hv
  obtain ⟨A,la,uv⟩ := (orbit u (sub u bu) v).mp hv
  exact closed A la u v uv bu

#print axioms match_orbit_law
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
