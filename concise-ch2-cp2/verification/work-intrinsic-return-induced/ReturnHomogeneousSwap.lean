import ReturnHomogeneousMetric

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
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

open HistoricalGram
variable {s : Bool} {q r : X} {A B C U V W : X × X × X}


theorem hg_scaled_valid (h : hg_scale Q e f k A B) :
    hg_vector Q e A ∧ hg_vector Q e B :=
  ⟨⟨(product_axes h.1).2,(product_axes h.2.1).2,(product_axes h.2.2).2⟩,
   product_axis h.1,product_axis h.2.1,product_axis h.2.2⟩

theorem hg_retained_valid (p : Spine Q e f o) (add : hg_plus Q e f W U A) :
    hg_vector Q e U :=
  ⟨((p.incidence.projective_plus p.moves _ _ _).mpr add.1).2.1,
   ((p.incidence.projective_plus p.moves _ _ _).mpr add.2.1).2.1,
   ((p.incidence.projective_plus p.moves _ _ _).mpr add.2.2).2.1⟩

/-- The projection on the retained pole swaps the two vectors.
The candidate is defined at all directions, including null ones. -/
theorem hg_swap (p : Spine Q e f o) (proj : hg_project Q e f o s A B U W k) :
    hg_project Q e f o s A U W U e := by
  have ops := Seed.moves p.incidence p.moves
  have hu := hg_retained_valid p proj.2.2
  obtain ⟨hb,hw⟩ := hg_scaled_valid proj.2.1
  have orth := hg_orthogonal p hb hu hw proj
  exact ⟨orth.2,⟨p.unit_left hu.1,p.unit_left hu.2.1,p.unit_left hu.2.2⟩,
    ops.commute p.origin proj.2.2.1,ops.commute p.origin proj.2.2.2.1,
    ops.commute p.origin proj.2.2.2.2⟩

/-- On the non-null domain the spread at the projected vector is the
original quadrance, and the new quadrance is the original spread. -/
theorem hg_projection_identity (p : Spine Q e f o)
    (reading : hg_read Q e f o s A B q t) (proj : hg_project Q e f o s A B U W k)
    (norm : hg_form Q e f s U U r) (live : ¬ Origin Q r) :
    hg_read Q e f o s A U t q := by
  obtain ⟨u,v,C,V,j,x,y,aa,bb,nu,nv,old,cc,vv,qu,tu⟩ := reading
  have ha : hg_vector Q e A := ⟨proj.2.2.1.1,proj.2.2.2.1.1,proj.2.2.2.2.1⟩
  have hb := (hg_scaled_valid proj.2.1).1
  obtain ⟨_,_,ab⟩ := hg_value p s ha hb
  obtain ⟨Z,T,i,_,_,_,_,one⟩ := hg_projection p ha hb ab bb nv
  have cu := (one C V j old).1.trans (one U W k proj).1.symm
  have vw := (one C V j old).2.1.trans (one U W k proj).2.1.symm
  subst C
  subst V
  have eq := hg_unique p cc norm
  subst x
  exact ⟨u,r,W,U,e,y,r,aa,norm,nu,live,hg_swap p proj,vv,norm,tu,qu⟩

#print axioms hg_scaled_valid
#print axioms hg_retained_valid
#print axioms hg_swap
#print axioms hg_projection_identity

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
