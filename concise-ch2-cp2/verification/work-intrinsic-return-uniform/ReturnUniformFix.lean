import ReturnUniformSpace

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

/-- A moving row must lie in every fixed direction. For this implication
    no action on the opposite endpoint of incidence is assumed. -/
theorem uf_spread (g : gr_base Q e o M) (p : Generation.Parallel Q P)
    (oo : P o o) (xy : P x y) :
    SameRow Q x y ∨ ∀ a b, P a b → SameRow Q a b → Radial Q a x := by
  obtain ⟨u,r,s⟩ := uf_aligned g p oo xy
  rcases r with eq|miss
  · subst u
    exact .inl s
  right
  intro a b ab fixed
  right
  rintro ⟨t,at',xt⟩
  have live : ¬ Origin Q t := fun z => z x (g.1 x t xt)
  have high := (p.compare live ab xy).mp (rb_shift_meet g.1 at' xt)
  have yt := (high t (.inl rfl)).mp ((fixed t).mp at')
  exact miss ⟨t,xt,(s t).mpr yt⟩

/-- Any nonzero direction has a transverse direction. -/
theorem uf_outside (g : gr_base Q e o M) (nx : ¬ Origin Q x) : ¬ ∀ y, Aligned Q x y := by
  have z := (gr_origin g).1
  have l := ex_live_e g.1 g.2.1
  have s := sx_graph g.1 z l
  have ax := gr_axes g.1 z l (gr_local g)
  have rot := gr_orient s g.2.2.2.1
  have ho := (s.origin o).mp z
  obtain ⟨f,_,_,nf,ef,_⟩ := g.2.2.2.2
  obtain ⟨k,nk,kx⟩ := tr_perp ho (fun h => l ((s.origin e).mpr h)) ax rot
    (fun h => nf ((s.origin f).mpr h)) ((sc_transfer s).mp ef) x
  have xk := sc_reverse ho ax rot (fun h => nx ((s.origin _).mpr h)) kx
  exact ge_off g.1 (fun h => nk ((s.origin k).mp h)) ((sc_transfer s).mpr xk)

theorem uf_swap_line (g : gr_base Q e o M) (nx : ¬ Origin Q x) (na : ¬ Origin Q a)
    (ax : Aligned Q a x) : Aligned Q x y → Aligned Q a y := by
  have z := (gr_origin g).1
  have l := ex_live_e g.1 g.2.1
  have s := sx_graph g.1 z l
  obtain ⟨_,_,m,ea⟩ := sc_orbit ((s.origin o).mp z) (gr_axes g.1 z l (gr_local g))
    (gr_orient s g.2.2.2.1) (fun h => na ((s.origin _).mpr h))
    (fun h => nx ((s.origin _).mpr h)) ((aligned_change s _ _).mp ax)
  exact fun xy => (aligned_change s _ _).mpr (total_on_axis m ea ((aligned_change s _ _).mp xy))

/-- A parallel motion fixing zero and one other row fixes every row. -/
theorem uf_centred (g : gr_base Q e o M) (p : Generation.Parallel Q P)
    (oo : P o o) (na : ¬ Origin Q a) (ab : P a b) (fixed : SameRow Q a b)
    (xy : P x y) : SameRow Q x y := by
  rcases uf_spread g p oo xy with row|off
  · exact row
  have ax : Aligned Q a x := ⟨x,off _ _ ab fixed,fun _ => Iff.rfl⟩
  have zero : Origin Q x := by
    intro t xt
    have nx : ¬ Origin Q x := fun h => h t xt
    apply uf_outside g na
    intro u
    obtain ⟨v,uv⟩ := p.total u
    rcases uf_spread g p oo uv with same|sep
    · exact uf_swap_line g nx na ax (total_aligned_flip ⟨x,off _ _ uv same,fun _ => Iff.rfl⟩)
    exact ⟨u,sep _ _ ab fixed,fun _ => Iff.rfl⟩
  have zy := (uf_live g p oo xy).mp zero
  exact fun t => ⟨fun k => (zero t k).elim,fun k => (zy t k).elim⟩

#print axioms uf_spread
#print axioms uf_outside
#print axioms uf_swap_line
#print axioms uf_centred
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
