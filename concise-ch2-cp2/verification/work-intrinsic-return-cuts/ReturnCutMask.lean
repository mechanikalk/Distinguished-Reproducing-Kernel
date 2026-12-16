import ReturnFibreProgress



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


variable {L : X → X → X → Prop} {P : X → X → Prop} {s u' : Bool}

/-- Read the sign from the zero positions alone, without a mark. -/
theorem kc_loop (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (v : Agree K (Dual Q e s)) : (∃ x, KernelEdges K x x) ↔ s=false := by
  constructor
  · rintro ⟨x,l⟩
    cases s
    · exact rfl
    exact (prc_free p anc ab x ((dual_edges p anc ab x x).mpr ((v.edges x x).mp l))).elim
  intro eq
  obtain ⟨_,a,_,edge⟩ := (read_sign p anc ab s v).mpr eq
  exact ⟨a,edge⟩

/-- Matching the zero positions of one unlabelled member of each pair
    recovers the sign and incidence, allowing different initial marks. -/
theorem kc_mask (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (v : Agree K (Dual Q e s)) (p' : Spine P a b c) (anc' : Anchor P a)
    (ab' : Abelian P a b) (v' : Agree L (Dual P a u'))
    (m : Equivalent (KernelEdges K) (KernelEdges L)) :
    s=u' ∧ Equivalent Q P := by
  have bit := (kc_loop p anc ab v).symm.trans
    ((exists_congr fun x => m x x).trans (kc_loop p' anc' ab' v'))
  have same : s=u' := by
    cases s
    · exact (bit.mp rfl).symm
    cases u'
    · exact (Bool.noConfusion (bit.mpr rfl))
    · exact rfl
  have pole := (read_sign p anc ab s v).trans (bit.trans (read_sign p' anc' ab' u' v').symm)
  have edges : Equivalent (TableEdges K) (TableEdges L) :=
    fun x y => or_congr (and_congr pole (Equivalent.negative m x y))
      (and_congr (not_congr pole) (m x y))
  refine ⟨same,?_⟩
  intro x y
  exact (table_edges p anc ab s x y).trans ((v.table x y).symm.trans
    ((edges x y).trans ((v'.table x y).trans (table_edges p' anc' ab' u' x y).symm)))

/-- The output label of a constant row is the only calibration needed
    in addition to this binary observation. -/
theorem kc_sparse (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (v : Agree K (Dual Q e s)) (p' : Spine P a b c) (anc' : Anchor P a)
    (ab' : Abelian P a b) (v' : Agree L (Dual P a u')) :
    Agree K L ↔ Equivalent (KernelEdges K) (KernelEdges L) ∧
      ∃ i j h, ConstantRow K i h ∧ ConstantRow L j h := by
  constructor
  · intro same
    obtain ⟨i,row⟩ := (read_unit p anc ab s v e).mpr rfl
    exact ⟨same.edges,i,i,e,row,(same.row i e).mp row⟩
  rintro ⟨m,i,j,h,g,k⟩
  obtain ⟨eq,w⟩ := kc_mask p anc ab v p' anc' ab' v' m
  have mark := ((read_unit p anc ab s v h).mp ⟨i,g⟩).symm.trans
    ((read_unit p' anc' ab' u' v' h).mp ⟨j,k⟩)
  subst a
  subst u'
  exact fun x y z => (v x y z).trans ((w.dual e s x y z).trans (v' x y z).symm)

#print axioms kc_loop
#print axioms kc_mask
#print axioms kc_sparse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
