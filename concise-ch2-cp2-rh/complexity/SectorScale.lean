import SectorDecision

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

/-- Polynomial cost graphs, generated inside the recovered arithmetic.
    The constant can be any count, and there is one size variable. -/
def SectorPoly (Q : X → X → Prop) (e o : X) (F : X → X → Prop) : Prop :=
  ∀ C : (X → X → Prop) → Prop,
    (∀ a, rc_count Q e o a → C (fun _ b => SameRow Q a b)) →
    C (fun n b => SameRow Q n b) →
    (∀ A B, C A → C B → C (fun n c => ∃ a b, A n a ∧ B n b ∧ IntrinsicSum Q a b c)) →
    (∀ A B, C A → C B → C (fun n c => ∃ a b, A n a ∧ B n b ∧ am_mul Q e o a b c)) →
    C F

variable {F G : X → X → Prop}

/-- Cost graphs produce counts and are single-valued up to row equality.
    In particular no budget can be satisfied by an empty graph. -/
theorem sector_scale (w : rw_marked Q e o f M D P)
    (poly : SectorPoly Q e o F) (hn : rc_count Q e o n) :
    ∃ c, F n c ∧ rc_count Q e o c ∧ ∀ d, F n d → SameRow Q c d := by
  refine poly (fun A => ∃ c, A n c ∧ rc_count Q e o c ∧ ∀ d, A n d → SameRow Q c d)
    ?_ ?_ ?_ ?_
  · exact fun a ha => ⟨a,am_refl,ha,fun _ h => h⟩
  · exact ⟨n,am_refl,hn,fun _ h => h⟩
  · rintro A B ⟨a,u,ha,ua⟩ ⟨b,v,hb,vb⟩
    obtain ⟨c,s⟩ := (an_group w).reversible.toProbeSum.total a b
    refine ⟨c,⟨a,b,u,v,s⟩,count_add w ha hb s,?_⟩
    rintro d ⟨i,j,p,q,t⟩
    exact (an_group w).single ((ag_rows w (ua i p) (vb j q) am_refl).mp s) t
  rintro A B ⟨a,u,ha,ua⟩ ⟨b,v,hb,vb⟩
  obtain ⟨c,s,_⟩ := am_total w (am_star_axis w (rc_self w ha)) b
  refine ⟨c,⟨a,b,u,v,s⟩,count_mul w ha hb s,?_⟩
  rintro d ⟨i,j,p,q,t⟩
  exact am_congr w s t (ua i p) (vb j q)

theorem sector_add_poly (u : SectorPoly Q e o F) (v : SectorPoly Q e o G) :
    SectorPoly Q e o (fun n c => ∃ a b, F n a ∧ G n b ∧ IntrinsicSum Q a b c) :=
  fun C const size plus times =>
    plus F G (u C const size plus times) (v C const size plus times)

/-- The bound is fixed for the family before the size or input is seen.
    A diagram may depend on size. No machine uniformity is postulated. -/
def SectorLow (Q : X → X → Prop) (e o : X) (T : X → X → Prop) :=
  ∃ F, SectorPoly Q e o F ∧ ∀ n, rc_count Q e o n → ∃ c, F n c ∧ T n c

/-- Decision by input probes. -/
def SectorP (Q : X → X → Prop) (e o : X) (L : X → X → X → Prop)
    (R : X → (I → X) → Prop) :=
  SectorLow Q e o (fun n c => SectorFind Q e o L c (R n))

/-- Existential verification by an arbitrary relation on a supplied row.
    The verifier must decide its relation for every input and row. -/
def SectorNP₁ (Q : X → X → Prop) (e o : X) (L : X → X → X → Prop)
    (R : X → (I → X) → Prop) :=
  SectorLow Q e o (fun n c => ∃ V, SectorTest Q e o L c V ∧
    ∀ x, R n x ↔ ∃ y, V x y)

/-- Verification of the entire graph of a prescribed bit-valued task. -/
def SectorGraphLow (Q : X → X → Prop) (e o : X) (L : X → X → X → Prop)
    (R : X → (I → X) → Prop) :=
  SectorLow Q e o (fun n c => SectorTest Q e o L c (SectorGraph Q (R n)))

#print axioms SectorPoly
#print axioms sector_scale
#print axioms sector_add_poly
#print axioms SectorLow
#print axioms SectorP
#print axioms SectorNP₁
#print axioms SectorGraphLow
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
