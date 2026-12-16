import ReturnPolarityRecord
import ReturnUniformFlipHistory
import ReturnUniformSize

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}


variable {L : X → X → X → Prop}

/-- The two incidence tables have the same symmetries and no
    correspondence carrying incidence from one to the other. -/
theorem po_distinct (t : po_observe Q e K L) :
    (∀ D, Bridge (Links K) (Links K) D ↔ Bridge (Links L) (Links L) D) ∧
    ¬ ∃ D, Bridge (Links K) (Links L) D := by
  obtain ⟨q,_,_,g,r⟩ := po_sound t
  obtain ⟨u,v,_⟩ := po_outputs t
  have i := po_admits q
  have j : po_datum (po_core Q) := i.1
  constructor
  · intro D
    constructor
    · intro b
      have k : Bridge (po_core Q) (po_core Q) D :=
        ⟨b.left,b.right,fun x y => (u _ _).trans ((b.edge x y).trans (u _ _).symm)⟩
      exact ⟨b.left,b.right,fun x y =>
        (v _ _).symm.trans ((((po_group j).mpr k).edge x y).trans (v _ _))⟩
    intro b
    have k : Bridge (po_other (po_core Q)) (po_other (po_core Q)) D :=
      ⟨b.left,b.right,fun x y => (v _ _).trans ((b.edge x y).trans (v _ _).symm)⟩
    exact ⟨b.left,b.right,fun x y =>
      (u _ _).symm.trans ((((po_group j).mp k).edge x y).trans (u _ _))⟩
  rintro ⟨D,b⟩
  have w := (po_pole_reply g r).2.1
  exact po_separate g.1 ⟨D,b.left,b.right,fun x y =>
    (u _ _).trans ((b.edge x y).trans (w _ _).symm)⟩

/-- A relation that previously failed the compact-side test can be
    recovered exactly as the incidence of the reciprocal kernel. -/
theorem po_rescue_closed :
    ∃ (X : Type) (Q : X → X → Prop) (a o e b : X) (M : X → X → Prop) (K L : X → X → X → Prop),
      gr_base Q a o M ∧ Q e e ∧ (¬ ∃ u v T, gr_return Q u v T) ∧
      po_observe Q b K L ∧ Equivalent Q (Links L) ∧
      ¬ ∃ D, Bridge (Links K) (Links L) D := by
  obtain ⟨X,Q,a,o,e,M,g,loop,_,_,no⟩ := uf_flip_closed
  obtain ⟨b,K,L,t⟩ := (po_equivalence (Q:=Q)).mp ⟨_,_,_,g⟩
  refine ⟨X,Q,a,o,e,b,M,K,L,g,loop,no,t,?_,(po_distinct t).2⟩
  rcases (po_outputs t).2.2 with ⟨k,_⟩|⟨l,_⟩
  · obtain ⟨_,_,_,h,r⟩ := po_sound t
    exact False.elim (uf_clean h e ((uf_links h r e e).mpr ((k e e).mp loop)))
  exact l

/-- A countable successful observation cannot carry even one of
    its kernels onto a solution with all predicates as row readings. -/
theorem po_size_closed :
    ∃ (X : Type) (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop), po_observe Q e K L ∧
      (∃ put : Nat → X, ∀ x, ∃ n, put n=x) ∧
      ∀ (Y : Type) (R : Y → Y → Prop) (E : Y) (A B : Y → Y → Y → Prop), po_observe R E A B →
        ∀ (S : Y → Prop) (read : Y → Nat → Prop),
        (∀ u v, S u → S v → SameRow (po_core R) u v → ∀ n, read u n ↔ read v n) →
        (∀ P : Nat → Prop, ∃ y, S y ∧ ∀ n, read y n ↔ P n) →
        ¬ ∃ H : X → Y → Prop, (∀ x, ∃ u, H x u) ∧ (∀ u, ∃ x, H x u) ∧
          (ir_carry H K A ∨ ir_carry H L B) := by
  obtain ⟨X,Q,q,num,_⟩ := uf_size_closed
  obtain ⟨e,K,L,t⟩ := (po_equivalence (Q:=Q)).mp q.1
  refine ⟨X,Q,e,K,L,t,num,?_⟩
  rintro Y R E A B s S read stable full ⟨H,l,r,carry⟩
  have c := po_class t s
  have m : ∃ G, Bridge Q R G ∨ Bridge Q (po_other R) G := by
    rcases carry with k|k
    · exact c.1.mpr ⟨H,l,r,k⟩
    exact c.2.1.mpr ⟨H,l,r,k⟩
  obtain ⟨G,g⟩ := m
  exact uf_size_omit num ((po_match (po_sound t).1 (po_sound s).1).mpr g) S read stable full

#print axioms po_distinct
#print axioms po_rescue_closed
#print axioms po_size_closed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
