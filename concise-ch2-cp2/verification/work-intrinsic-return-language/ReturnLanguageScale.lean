import ReturnFocusLiteral
import ReturnFocusModels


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

/-- The origin goes to the origin. Elsewhere use the trace of
    the marked motion. The output may have several names. -/
def ptl_scale (Q : X → X → Prop) (e a x y : X) :=
  Radial Q e a ∧ ((Origin Q a ∧ Origin Q y) ∨
    (¬ Origin Q a ∧ ∃ w, fc_trace Q e a x w ∧ SameRow Q w y))

theorem ptl_scale_iff (h : fc_basis Q e o) (a x y : X) :
    ptl_scale Q e a x y ↔ ProjectiveScale Q e a x y := by
  obtain ⟨g,c⟩ := fc_iff.mp h
  obtain ⟨Y,R,G,E,F,O,d,sep,de,_,st,_⟩ := ir_solve g c
  have p := (start_iff.mp st).realizes.spine
  have pin : DistinctAxis Q e := ir_distinct g (ir_shorten g c).2
  have sr : DistinctAxis R E := fun _ r => sep _ _ r
  obtain ⟨A,da⟩ := d.left a
  obtain ⟨U,dx⟩ := d.left x
  obtain ⟨V,dy⟩ := d.left y
  have move := ir_carry_scale pin sr d de da dx dy
  have compare (ra : Radial Q e a) :
      ((Origin Q a ∧ Origin Q y) ∨ (¬ Origin Q a ∧ ∃ w, fc_trace Q e a x w ∧ SameRow Q w y)) ↔
      ProjectiveScale R E A U V := by
    obtain ⟨zero,ne,loc,_⟩ := fc_prepare (fc_local_of g c)
    rcases ct_partner loc ra with eq|⟨M,N,m,ea⟩
    · subst a
      have za := (d.origin da).mp zero
      have atZero : ProjectiveScale R E A U A :=
        (p.pin za).symm ▸ PolarSpectral.polar_spectral_zero p U
      constructor
      · rintro (⟨_,zy⟩|⟨bad,_⟩)
        · have eq := (p.pin za).trans (p.pin ((d.origin dy).mp zy)).symm
          exact Eq.mp (congrArg (ProjectiveScale R E A U) eq) atZero
        · exact (bad zero).elim
      intro sc
      have eq := sep _ _ (contact_scale_row p atZero sc)
      exact .inl ⟨zero,(d.origin dy).mpr (eq ▸ za)⟩
    obtain ⟨w,xw⟩ := m.1.1 x
    obtain ⟨W,dw⟩ := d.left w
    have lift := ir_pair d m
    have sc := Paired.move_scale p (sc_parallel p lift) (sc_fixed p lift)
      (show ir_push G M E A from ⟨_,_,de,da,ea⟩)
      (show ir_push G M U W from ⟨_,_,dx,dw,xw⟩)
    have live : ¬ Origin Q a := fun t => ne ((sc_origin m ea).mpr t)
    constructor
    · rintro (⟨bad,_⟩|⟨_,v,t,vy⟩)
      · exact (live bad).elim
      have row : SameRow Q w y := fun b => (fc_exact g c m ea xw t b).symm.trans (vy b)
      exact Eq.mp (congrArg (ProjectiveScale R E A U) (sep _ _ ((ir_push_row d dw dy).mp row))) sc
    intro q
    exact .inr ⟨live,w,fc_trace_of m ea xw,(ir_push_row d dw dy).mpr (contact_scale_row p sc q)⟩
  exact ⟨fun t => move.mpr ((compare t.1).mp t.2),
    fun t => ⟨t.1,(compare t.1).mpr (move.mp t)⟩⟩

#print axioms ptl_scale
#print axioms ptl_scale_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
