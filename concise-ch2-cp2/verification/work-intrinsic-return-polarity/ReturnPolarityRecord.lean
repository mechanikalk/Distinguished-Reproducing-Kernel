import ReturnPolarityRecovery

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

theorem po_total (t : po_observe Q e K L) (x y : X) :
    (∃ z, K x y z) ∧ ∃ z, L x y z := by
  obtain ⟨_,o,M,h,r⟩ := po_sound t
  obtain ⟨k,l⟩ := (uf_test h).mp r
  obtain ⟨b,c⟩ := ex_reconstruct (gr_exact.mp h)
  obtain ⟨z,_,kz,_⟩ := (ir_read b c).2 x y
  obtain ⟨p,Y,R,G,E,F,O,d,sep,de,dz,st,_⟩ := ir_iff.mp ⟨b,c⟩
  have s : DistinctAxis R E := fun _ row => sep _ _ row
  have a := sx_table st
  obtain ⟨q,anc,ab,val⟩ := datum_iff.mp a.1
  have du : Partners (Dual R E true) (Dual R E false) E F O :=
    partners_iff.mpr ⟨q,anc,ab,val,a.2.dual E false⟩
  obtain ⟨u,dx⟩ := d.left x
  obtain ⟨v,dy⟩ := d.left y
  obtain ⟨w,lc⟩ := du.2.1 u v
  obtain ⟨i,di⟩ := d.right w
  exact ⟨⟨z,(k _ _ _).mpr kz⟩,i,(l _ _ _).mpr ((ir_carry_dual p s d de false dx dy di).mpr lc)⟩

theorem po_fold (t : po_observe Q e K L) (n : Nat) (P : Prop) :
    (fold_record K n P ↔ P) ∧ (fold_record L n P ↔ P) := by
  obtain ⟨_,o,M,g,r⟩ := po_sound t
  obtain ⟨p,c⟩ := ex_reconstruct (gr_exact.mp g)
  have k := ((uf_test g).mp r).1
  have z := (gr_origin g.1).1
  have zk := ((uf_links g r).origin o).mp z
  have row : ConstantRow K o e := (k.row o e).mpr (ir_mark p c).2.1
  obtain ⟨_,v,_,rl,_⟩ := po_pole_reply g r
  have zl := (v.origin o).mp ((po_org g.1 (po_opposite g.1)).mpr z)
  exact ⟨⟨fold_read _ _,ir_write zk row (fun x => (po_total t x x).1) n P⟩,
    ⟨fold_read _ _,ir_write zl ((rl o e).mpr ⟨rfl,rfl⟩) (fun x => (po_total t x x).2) n P⟩⟩

/-- Record the recovered input and the recovery rules on both tables.
    Reading a record still requires its proof. -/
theorem po_record (t : po_observe Q e K L) (n m : Nat) :
    fold_record K n (fold_record L m
      (po_datum Q ∧ po_observe Q e K L ∧ po_observe (Links K) e K L ∧
        po_observe (Links L) e K L ∧
        (∀ (Y : Type) (R : Y → Y → Prop), po_datum R ↔ ∃ i A B, po_observe R i A B) ∧
        (∀ j P, (fold_record K j P ↔ P) ∧ (fold_record L j P ↔ P)))) := by
  exact (po_fold t n _).1.mpr ((po_fold t m _).2.mpr
    ⟨(po_sound t).1,t,(po_repeat t).1,(po_repeat t).2,fun _ _ => po_equivalence,po_fold t⟩)

#print axioms po_total
#print axioms po_fold
#print axioms po_record
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
