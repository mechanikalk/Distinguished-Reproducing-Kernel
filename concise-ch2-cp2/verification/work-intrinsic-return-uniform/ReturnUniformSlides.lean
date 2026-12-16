import ReturnUniformCorrect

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


variable {P R U V A B T : X → X → Prop}

theorem uf_reverse (g : gr_base Q e o M) (ny : ¬ Origin Q y)
    (q : sx_quiet Q x y) : sx_quiet Q y x := by
  have z := (gr_origin g).1
  have l := ex_live_e g.1 g.2.1
  have s := sx_graph g.1 z l
  exact (sc_transfer s).mpr (sc_reverse ((s.origin o).mp z) (gr_axes g.1 z l (gr_local g))
    (gr_orient s g.2.2.2.1) (fun h => ny ((s.origin y).mpr h)) ((sc_transfer s).mp q))

/-- Transport the compensated motion to any point on the reference axis.
    No length comparison at the new point is required. -/
theorem uf_axis_slide (g : gr_base Q e o M) (nk : ¬ Origin Q k)
    (al : Aligned Q e a) (ka : Same Q k o a) : ∃ T, Slide Q k T ∧ T o a := by
  obtain ⟨z,c,_⟩ := gr_origin g
  have l := ex_live_e g.1 g.2.1
  have ne : e≠o := fun eq => l ((c _).mpr eq)
  rcases ct_partner (gr_local g) (ge_aligned l ne g.2.2.1 al) with eq|⟨U,V,d,ea⟩
  · subst a
    refine ⟨Eq,⟨⟨fun _ => ⟨_,rfl⟩,fun _ => ⟨_,rfl⟩,?_⟩,?_⟩,rfl⟩
    · rintro _ _ _ _ _ _ rfl rfl
      exact Iff.rfl
    rintro _ _ rfl
    exact ident
  have na := fun h => l ((sc_origin d ea).mpr h)
  have ak := uf_reverse g na (x:=k) (fun t rt h => z t ((ka t rt).mpr h))
  have ek : sx_quiet Q e k := by
    intro t rt kt
    obtain ⟨v,rv,row⟩ := total_aligned_flip ((d.1.2.2 ea t).mp
      (total_aligned_flip (show Aligned Q e t from ⟨t,rt,fun _ => Iff.rfl⟩)))
    exact ak v rv (g.1 _ _ ((row k).mpr (g.1 _ _ kt)))
  obtain ⟨_,_,_,_,oe,sl⟩ := uf_slide_unit g nk ek
  obtain ⟨p,oo⟩ := uf_pair g d
  exact ⟨_,via_motion (parallel_reverse p) nk sl,o,e,oo,oe,ea⟩

theorem uf_begin (g : gr_base Q e o M) (nk : ¬ Origin Q k)
    (ka : Same Q k o a) : ∃ T, Slide Q k T ∧ T o a := by
  obtain ⟨b,D,d,ab,al⟩ := g.2.2.2.1 a
  obtain ⟨j,kj⟩ := d.left k
  obtain ⟨t,ot⟩ := d.left o
  obtain ⟨z,c,_⟩ := gr_origin g
  have oo : D o o := (c t).mp ((d.origin ot).mp z) ▸ ot
  obtain ⟨T,s,ob⟩ := uf_axis_slide g (fun h => nk ((d.origin kj).mpr h)) al (d.same kj oo ab ka)
  exact ⟨_,via_slide d kj s,o,b,oo,ob,ab⟩

/-- All slides exist, even if the specified displacement has a fixed
    point and the entire incidence graph admits no calibrated unit. -/
theorem uf_slides (g : gr_base Q e o M) : Generation.Slides Q := by
  intro k nk x y s
  obtain ⟨T,t,ox⟩ := uf_move g x
  obtain ⟨a,ay⟩ := t.onto y
  obtain ⟨A,sl,oa⟩ := uf_begin g nk ((t.compare nk ox ay).mpr s)
  exact ⟨_,via_motion (parallel_reverse t) nk sl,o,a,ox,oa,ay⟩

#print axioms uf_reverse
#print axioms uf_axis_slide
#print axioms uf_begin
#print axioms uf_slides
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
