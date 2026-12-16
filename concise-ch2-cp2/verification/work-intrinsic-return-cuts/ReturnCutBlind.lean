import ReturnCutMask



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


variable {L A B : X → X → X → Prop} {s s' : Bool}

theorem kc_either (du : Partners K L e f o) (s : Bool) :
    Agree (if s then K else L) (Dual (KernelEdges K) e s) := by
  obtain ⟨_,_,_,k,l⟩ := partners_iff.mp du
  cases s
  · exact l
  · exact k

/-- Observe one member of each pair. Neither the sign, the incidence
    relation, the unit, the origin nor the auxiliary marks must be
    identified beforehand. Only the positions carrying a constant row
    and the value of one constant row are compared. -/
theorem kc_blind (du : Partners K L e f o) (dv : Partners A B a b c) (s s' : Bool) :
    let U := if s then K else L
    let V := if s' then A else B
    (Equivalent (KernelEdges U) (KernelEdges V) ∧
      ∃ i j h, ConstantRow U i h ∧ ConstantRow V j h) ↔
      s=s' ∧ e=a ∧ o=c ∧ Agree K A ∧ Agree L B := by
  intro U V
  obtain ⟨p,anc,ab,_⟩ := partners_iff.mp du
  obtain ⟨p',anc',ab',_⟩ := partners_iff.mp dv
  have v := kc_either du s
  have v' := kc_either dv s'
  constructor
  · rintro ⟨m,i,j,h,r,t⟩
    obtain ⟨sg,w⟩ := kc_mask p anc ab v p' anc' ab' v' m
    have mark := ((read_unit p anc ab s v h).mp ⟨i,r⟩).symm.trans
      ((read_unit p' anc' ab' s' v' h).mp ⟨j,t⟩)
    subst a
    exact ⟨sg,rfl,p'.pin ((w.origin o).mp p.origin),du.unique dv w⟩
  rintro ⟨eq,_,_,k,l⟩
  apply (kc_sparse p anc ab v p' anc' ab' v').mp
  subst s'
  cases s
  · exact l
  · exact k

/-- Either complete table identifies the whole pair, even across
    initially unrelated presentations on the same point names. -/
theorem kc_member (du : Partners K L e f o) (dv : Partners A B a b c) (s s' : Bool) :
    Agree (if s then K else L) (if s' then A else B) ↔
      s=s' ∧ e=a ∧ o=c ∧ Agree K A ∧ Agree L B := by
  obtain ⟨p,anc,ab,_⟩ := partners_iff.mp du
  obtain ⟨p',anc',ab',_⟩ := partners_iff.mp dv
  exact (kc_sparse p anc ab (kc_either du s) p' anc' ab' (kc_either dv s')).trans
    (kc_blind du dv s s')

#print axioms kc_either
#print axioms kc_blind
#print axioms kc_member
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
