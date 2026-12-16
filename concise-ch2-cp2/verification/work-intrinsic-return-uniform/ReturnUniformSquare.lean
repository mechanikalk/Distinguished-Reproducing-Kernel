import ReturnUniformSlides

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

theorem uf_classify (g : gr_base Q e o M) (x : X) :
    (Origin Q x ↔ x=o) ∧ (x=o ∨ ∃ t, Q x t) :=
  ex_classify g.1 g.2.1 (gr_local g).1 (fun _ r => ct_partner (gr_local g) r) g.2.2.2.1 x

theorem uf_local (g : gr_base Q e o M) : rb_local Q e o := by
  have l := ex_live_e g.1 g.2.1
  exact ge_local g.1 l (fun eq => l ((uf_classify g e).1.mpr eq)) g.2.2.1

theorem uf_pin (g : gr_base Q e o M) : DistinctAxis Q e :=
  rb_axis g.1 (gr_origin g).1 (ex_live_e g.1 g.2.1) (uf_local g)

theorem uf_not_quiet (g : gr_base Q e o M) : ¬ sx_quiet Q e e :=
  fun q => (gr_origin g).1 e (((ex_contact g.1 g.2.1 (gr_local g).1).2 _ _ g.2.1.2.1).mpr q)

theorem uf_positive (g : gr_base Q e o M) : ∃ t, Radial Q e t ∧ Q e t :=
  (ex_decide g.1 g.2.1 (gr_local g).1 e).resolve_right (uf_not_quiet g)

theorem uf_away (g : gr_base Q e o M) (nf : ¬ Origin Q f) (ef : sx_quiet Q e f) :
    ¬ Aligned Q e f := by
  have z := (gr_origin g).1
  have l := ex_live_e g.1 g.2.1
  have s := sx_graph g.1 z l
  exact fun al => tr_away ((s.origin o).mp z) (gr_axes g.1 z l (gr_local g))
    (fun h => uf_not_quiet g ((sc_transfer s).mpr h)) (fun h => nf ((s.origin f).mpr h))
    ((sc_transfer s).mp ef) ((aligned_change s _ _).mp al)

/-- Repeated walks give genuine square roots on the axis before
    any requirement that the displacement keep growing. -/
theorem uf_square (g : gr_base Q e o M) : rb_square Q e o := by
  have ne := ex_live_e g.1 g.2.1
  have h := uf_local g
  obtain ⟨f,_,_,nf,ef,_⟩ := g.2.2.2.2
  have fe := uf_reverse g nf ef
  have away := uf_away g nf ef
  intro a b ra rb
  rcases h a b ra rb with eq|eq|⟨M,N,U,V,S,z,m,p,eb,az,w,_,ret⟩
  · exact .inl eq
  · exact .inr (.inl eq)
  obtain ⟨W,r,ea,bz⟩ := rb_trace w
  have off : ¬ S f := by
    intro sf
    have af : Aligned Q a f := ⟨_,ret _ sf,fun _ => Iff.rfl⟩
    exact away (total_aligned_flip (((sc_pair_run r m).1.2.2 ea f).mpr
      (total_aligned_flip af)))
  obtain ⟨H,J,l,_,twice⟩ := sc_halve r ne nf ef fe off m
  obtain ⟨t,et,ta⟩ := (twice _ _).mp ea
  obtain ⟨v,bv,vz⟩ := (twice _ _).mp bz
  exact .inr (.inr ⟨H,J,U,V,t,v,z,l,p,eb,az,et,ta,bv,vz⟩)

#print axioms uf_classify
#print axioms uf_local
#print axioms uf_pin
#print axioms uf_not_quiet
#print axioms uf_positive
#print axioms uf_away
#print axioms uf_square
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
