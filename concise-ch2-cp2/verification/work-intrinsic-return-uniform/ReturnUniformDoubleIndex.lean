import ReturnGrowExample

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


variable {U V : X → X → Prop}

open NativeIncidencePlane (Numeral)
variable {n m' : Nat}

/-- In the old unit coordinates the changed displacement is t ↦ 2t+1.
    The counter is used only to compare the successive readings. -/
def uf_double_index (n : Nat) : Nat := Nat.rec (motive := fun _ => Nat) 0 (fun _ i => i+i+1) n

theorem uf_double_less (h : n < m') : uf_double_index n < uf_double_index m' := by
  induction h with
  | refl => exact Nat.succ_le_succ (Nat.le_add_right _ _)
  | @step j _ ih =>
    have next : uf_double_index j < uf_double_index (j+1) :=
      Nat.succ_le_succ (Nat.le_add_right _ _)
    exact Nat.lt_trans ih next

/-- The images U(x) and V(t) coincide precisely at the doubled
    input t, in the direction of the reference. -/
theorem uf_double_preimage (p : Spine Q e f o) (sep : ∀ s t, SameRow Q s t → s=t)
    (d : sc_pair Q U V) (ea : U e a) (ba : V b a) (ee : Plus Q e f e e b)
    (rx : Radial Q e x) (xy : U x y) (ty : V t y) : Plus Q e f x x t := by
  have v := sc_swap (fun _ _ => p.symmetric) d
  obtain ⟨j,ej⟩ := v.1.1 e
  obtain ⟨s,bs⟩ := p.product ee.1 rx
  have xx := p.right_dist ee (p.unit_left rx) (p.unit_left rx) bs
  obtain ⟨w,sw⟩ := v.1.1 s
  have aw := p.associate (sc_product p v ej ee.1 ba) bs (sc_product p v ej xx.1 sw)
  have wy := p.incidence.rays.single aw (sc_product p d ea rx xy)
  subst w
  exact sep _ _ ((ge_rows v sw ty).mpr (fun _ => Iff.rfl)) ▸ xx

theorem uf_double_count (p : Spine Q e f o) (sep : ∀ s t, SameRow Q s t → s=t)
    (h : ex_joint Q e o M) (d : sc_pair Q U V) (ea : U e a) (ba : V b a)
    (ee : Plus Q e f e e b) (r : gr_path (Chain (Reverse V) (Chain M U)) o n y) :
    ∃ x, Numeral Q e f (uf_double_index n) x ∧ U x y := by
  refine r (fun i z => ∃ t, Numeral Q e f (uf_double_index i) t ∧ U t z)
    ⟨o,p.origin,sc_fixed p d⟩ ?_
  rintro i z w ⟨x,num,xz⟩ ⟨t,tz,u,tu,uw⟩
  obtain ⟨k,_,mk,only⟩ := index_value p (uf_double_index i)
  have rx : Radial Q e x := (only x num).symm ▸ mk.radial
  have xx := uf_double_preimage p sep d ea ba ee rx xz tz
  have et := (p.incidence.projective_plus p.moves _ _ _).mp ((ex_successor h xx.1).mp tu)
  have te := (Seed.moves p.incidence p.moves).commute p.origin et
  exact ⟨u,⟨t,History.index_sum p num num xx,te⟩,uw⟩

#print axioms uf_double_index
#print axioms uf_double_less
#print axioms uf_double_preimage
#print axioms uf_double_count
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
