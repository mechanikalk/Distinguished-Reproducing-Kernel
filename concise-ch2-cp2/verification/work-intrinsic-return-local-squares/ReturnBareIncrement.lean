import ReturnBareProduct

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

variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
variable {L : X → X → X → Prop}
/-- The contact at the marked point determines whether to reverse
    the input to the observed shift. -/
def ls_increment (Q : X → X → Prop) (e : X) (M : X → X → Prop) (x y : X) :=
  (¬ Q e e ∧ M x y) ∨ (Q e e ∧ ∃ z, mg_opposite Q x z ∧ M z y)

/-- The normalized anchor cannot have a self-contact. -/
theorem ls_no_loop (p : Spine Q e f o) (anc : Anchor Q e) : ¬ Q e e := by
  obtain ⟨z,v,h,rv,s,ve⟩ := anc
  obtain rfl := p.pin h
  intro ee
  have row : SameRow Q v e :=
    ge_touch (total_aligned_flip (show Aligned Q e v from ⟨v,rv,fun _ => Iff.rfl⟩)) ve ee
  have eq := (mg_negation_fixed p s).mp row
  exact p.origin e (eq ▸ ve)

theorem ls_increment_normal (w : ls_marked Q e o f M D)
    (cases : (A=Eq ∧ N=M) ∨ (Q e e ∧ A=po_neg Q o ∧ N=Chain (po_neg Q o) M))
    (g : uc_base (ProbeHit Q A) e o N) : Equivalent (ls_increment Q e M) N := by
  have fr := (ls_frame.mp ⟨f,D,w⟩).1
  have neg := mg_negative (ls_input.mp ⟨e,o,M,f,D,w⟩) fr
  rcases cases with ⟨rfl,rfl⟩|⟨loop,rfl,rfl⟩
  · obtain ⟨Y,R,F,E,I,O,d,_,_,de,_,p,anc⟩ := uc_plane g
    have no : ¬ Q e e := fun loop =>
      ls_no_loop p anc ((d.edge de de).mp ((identity_probe _ _).mpr loop))
    intro x y
    exact ⟨fun h => (h.resolve_right (fun a => no a.1)).2,fun h => .inl ⟨no,h⟩⟩
  intro x y
  constructor
  · intro h
    obtain ⟨_,z,l,r⟩ := h.resolve_left (fun a => a.1 loop)
    exact ⟨z,(neg _ _).mp l,r⟩
  rintro ⟨z,l,r⟩
  exact .inr ⟨loop,z,(neg _ _).mpr l,r⟩

/-- On the original radial names the measured increment agrees with
    intrinsic addition of the mark, independent of the displacement. -/
theorem ls_increment_iff (w : ls_marked Q e o f M D) (ry : Radial Q e y) :
    ls_increment Q e M x y ↔ IntrinsicSum Q e x y := by
  have b := ls_base w
  obtain ⟨A,N,cases,s,g⟩ := ent_origin (sgl_exact.mp (ls_frame.mp ⟨f,D,w⟩).1)
  obtain ⟨Y,R,F,E,I,O,d,sep,_,de,_,p,_⟩ := uc_plane g
  obtain ⟨u,xu⟩ := d.left x
  obtain ⟨v,yv⟩ := d.left y
  exact (ls_increment_normal w cases g x y).trans
    ((ent_step b s g d de p sep ry xu yv).trans
      ((ir_carry_sum d de xu yv).symm.trans (mi_sum b.1 s)))

#print axioms ls_increment
#print axioms ls_no_loop
#print axioms ls_increment_normal
#print axioms ls_increment_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
