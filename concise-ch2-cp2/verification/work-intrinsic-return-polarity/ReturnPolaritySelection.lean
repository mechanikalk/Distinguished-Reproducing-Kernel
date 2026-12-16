import ReturnPolarityObservation
import ReturnPolarityPoleMeter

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


variable {L A B : X → X → X → Prop}

theorem po_complete (q : po_datum Q) (h : gr_return (po_core Q) e o M)
    (r : uf_reply (po_core Q) e o K L) : po_observe Q e K L := by
  obtain ⟨p,Y,R,G,E,F,O,d,sep,de,dz,st,rep⟩ := ir_iff.mp (ex_reconstruct (gr_exact.mp h))
  have s : DistinctAxis R E := fun _ row => sep _ _ row
  have j := gr_exact.mpr (ex_transport (gr_exact.mp h) d de dz s)
  have thin : Thin R := fun row eq => eq (sep _ _ row)
  obtain ⟨T,t⟩ := po_keep_exact.mpr ⟨thin,_,j⟩
  have r' := (po_trial_return (po_keep_iff.mp t)).2.2
  obtain ⟨a,b⟩ := (uf_test j).mp r'
  obtain ⟨k,l⟩ := (uf_test h).mp r
  have u := ir_carry_dual p s d de
  refine ⟨(po_pin q e).mp p,Y,R,G,E,O,T,po_out q d,de,t,?_,?_⟩
  · exact fun dx dy dw => (k _ _ _).trans
      ((u true dx dy dw).trans (a _ _ _).symm)
  exact fun dx dy dw => (l _ _ _).trans
    ((u false dx dy dw).trans (b _ _ _).symm)

/-- The two formulations have the same binary inputs. -/
theorem po_equivalence : po_datum Q ↔ ∃ e K L, po_observe Q e K L := by
  constructor
  · intro q
    obtain ⟨e,o,M,K,L,h,r⟩ := uf_exists.mp (po_admits q)
    exact ⟨e,K,L,po_complete q h r⟩
  rintro ⟨_,_,_,t⟩
  exact (po_sound t).1

/-- All labels in both kernels can be computed on the incoming
    incidence, even when it was the reciprocal side. -/
theorem po_formula (q : po_datum Q) :
    po_observe Q e K L ↔ DistinctAxis Q e ∧ po_unit_row Q e ∧
      Agree K (Dual Q e true) ∧ Agree L (Dual Q e false) := by
  have u := po_core_dual q e
  constructor
  · intro t
    obtain ⟨_,o,M,h,r⟩ := po_sound t
    obtain ⟨p,v⟩ := (po_units q e).mp ⟨o,M,h⟩
    obtain ⟨k,l⟩ := (uf_test h).mp r
    exact ⟨p,v,fun x y z => (k x y z).trans (u true x y z),
      fun x y z => (l x y z).trans (u false x y z)⟩
  rintro ⟨p,v,k,l⟩
  obtain ⟨o,M,h⟩ := (po_units q e).mpr ⟨p,v⟩
  exact po_complete q h ((uf_test h).mpr
    ⟨fun x y z => (k x y z).trans (u true x y z).symm,
     fun x y z => (l x y z).trans (u false x y z).symm⟩)

/-- No geometric hypothesis is needed in this comparison. Either
    output table reports the same unit. -/
theorem po_agreement (t : po_observe Q e K L) (s : po_observe Q a A B) (x y : X) :
    (Agree K A ∧ Agree L B ↔ e=a) ∧
    ((∃ z, ReadS L x x z ∧ ReadS A y y z) ↔ e=a) := by
  obtain ⟨_,_,_,g,r⟩ := po_sound t
  obtain ⟨_,_,_,h,v⟩ := po_sound s
  have m := (po_pole_meter g r).2.2.1 x
  have n := uf_meter h v y
  have eq := uf_equal g h r v
  exact ⟨⟨fun b => (eq.1.mp b.1).symm,fun l => ⟨eq.1.mpr l.symm,eq.2 l.symm⟩⟩,
    ⟨fun ⟨z,p,k⟩ => ((m z).mp p).symm.trans ((n z).mp k),
     fun l => ⟨e,(m e).mpr rfl,(n e).mpr l⟩⟩⟩

#print axioms po_complete
#print axioms po_equivalence
#print axioms po_formula
#print axioms po_agreement
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
