import MarkEntry

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l m j' p q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {k s : X}

namespace ReflectionTest
open Marks
open Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

/- The joint scan reads the cubic graph before the table is known
   to coincide with that graph. -/
theorem joint_dual (s : OrbitSource K e f o) :
    Agree (JointRead K e f o) (Dual (Links K) e true) := by
  have p := s.diagonal.1.spine
  have a := s.diagonal.1.contact
  have eq := observe_renew p a s.diagonal.1.edges s.diagonal.1.probes
  have graph := (renew_exact s.diagonal.tests).both.2.1
  exact fun x y z => (joint_direct p s.site.1 a x y z).trans
    ((direct_observe p K x y z).trans ((eq x y z).trans (graph x y z)))

/- A single successful joint reading gives the stop needed to separate
   rows. No agreement with the table is required for this step. -/
theorem source_of_joint (frame : ProbeFrame K e f o) (sep : OrbitSeparated K e)
    (path : ∃ B, PathEquation K e f o B) (read : JointRead K e f o x y z) :
    OrbitSource K e f o := by
  obtain ⟨_,g⟩ := path
  obtain ⟨_,_,_,_,stop,_⟩ := read.2.2
  exact ⟨frame,sep,stop_thin g.rows stop,_,g⟩

/- The joint entry at the unit pair selects h. The only table cell
   tested against the joint reading is then (h,e), with h distinct from e. -/
theorem joint_cell_iff :
    ReturnsAt K e f o ↔
      ProbeFrame K e f o ∧ OrbitSeparated K e ∧ (∃ B, PathEquation K e f o B) ∧
      ∃ h z, JointEntry K e f o e e h ∧ JointRead K e f o h e z ∧ K h e z ∧
        ∀ t, K h e t → t=z := by
  constructor
  · intro r
    obtain ⟨h,_,two,_,_,cal⟩ := off_diagonal_return r.source.diagonal
    obtain ⟨⟨z,k,_⟩,one⟩ := cal.mp r
    exact ⟨r.source.1,r.orbitSeparated,r.source.2.2.2,h,z,
      (joint_form r.spine r.1 _ _ _).mpr (r.spine.unit_form two),
      (r.read _ _ _).mp k,k,fun t v => one t z v k⟩
  rintro ⟨frame,sep,path,h,z,entry,read,k,only⟩
  have s := source_of_joint frame sep path read
  have p := s.diagonal.1.spine
  obtain ⟨a,j,two,three,_,cal⟩ := off_diagonal_return s.diagonal
  obtain ⟨_,_,_,first⟩ := form_value p true e e
  have ha := (first h ((joint_form p s.site.1 _ _ _).mp entry)).trans
    (first a (p.unit_form two)).symm
  subst a
  obtain ⟨b,base,cube⟩ := (joint_dual s h e z).mp read
  obtain ⟨_,_,_,second⟩ := form_value p true h e
  have step := (Seed.moves p.incidence p.moves).commute p.origin three
  have bj := (second b base).trans (second j (p.unit_form step)).symm
  exact cal.mpr ⟨⟨z,k,bj ▸ cube⟩,fun u v ku kv => (only u ku).trans (only v kv).symm⟩

def LocalReturn (F : X → X → X) (e f o : X) :=
  let K := Entries F
  ProbeFrame K e f o ∧ OrbitSeparated K e ∧ (∃ B, PathEquation K e f o B) ∧
  ∃ h, JointEntry K e f o e e h ∧ JointRead K e f o h e (F h e)

theorem local_iff (F : X → X → X) : LocalReturn F e f o ↔ ReturnsAt (Entries F) e f o := by
  apply Iff.trans _ joint_cell_iff.symm
  constructor
  · rintro ⟨frame,sep,path,h,entry,read⟩
    exact ⟨frame,sep,path,h,F h e,entry,read,rfl,fun _ v => Eq.symm v⟩
  rintro ⟨frame,sep,path,h,z,entry,read,k,_⟩
  change F h e=z at k
  exact ⟨frame,sep,path,h,entry,k.symm ▸ read⟩

#print axioms joint_dual
#print axioms source_of_joint
#print axioms joint_cell_iff
#print axioms LocalReturn
#print axioms local_iff
end ReflectionTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
