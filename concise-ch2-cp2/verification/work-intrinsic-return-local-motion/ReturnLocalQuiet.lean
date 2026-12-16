import ReturnLocalBase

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
variable {s n g : X}


variable {A B : X → X → X → X → Prop} {r q : X}

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}
variable {V W Z P H J A₁ B₁ A₂ B₂ : X → Prop}
variable {α β γ δ ε ζ : (X → Prop) × (X → Prop)}

theorem lm_axes (g : lm_base Q e o) : AxisOrbit (sx_edges Q e o) e o := by
  obtain ⟨sym,zero,⟨_,step⟩,_,axis⟩ := g
  have ne := tr_live sym zero step
  have h := sx_graph sym zero ne
  apply rl_axes_from _ ((h.origin o).mp zero) (fun z => ne ((h.origin e).mpr z))
  intro a ra
  rcases axis a ((h.radial _ _).mpr ra) with eq|⟨⟨_,_,m,ea⟩,pin⟩
  · exact .inl eq
  exact .inr ⟨⟨_,_,sc_link sym h m,ea⟩,fun b row =>
    pin b fun t => (h a t).trans ((row t).trans (h b t).symm)⟩

theorem lm_axis_distinct (g : lm_base Q e o) : DistinctAxis Q e := by
  have ax := lm_axes g
  obtain ⟨sym,zero,⟨_,step⟩,_,axis⟩ := g
  have ne := tr_live sym zero step
  have h := sx_graph sym zero ne
  intro x y rx row
  rcases axis x rx with eq|⟨_,pin⟩
  · subst x
    exact ax.pin (fun z => ne ((h.origin _).mpr z))
      ((h.origin y).mp (fun t u => zero t ((row t).mp u)))
  exact pin y fun t => (row t).symm

/-- Move to the reference axis to decide whether a row is empty.
    The displacement gives a contact at the reference. -/
theorem lm_quiet_split (g : lm_base Q e o) (x : X) :
    Origin Q x ∨ ¬ Origin Q x := by
  obtain ⟨sym,zero,⟨_,step⟩,turn,axis⟩ := g
  obtain ⟨a,_,d,xa,b,rb,row⟩ := turn x
  have move := (ev_bridge sym d).origin xa
  rcases axis b rb with eq|⟨⟨_,_,m,eb⟩,_⟩
  · subst b
    exact .inl (move.mpr (fun t h => zero t ((row t).mpr h)))
  exact .inr fun z => tr_live sym zero step
    ((sc_origin m eb).mpr (fun t h => move.mp z t ((row t).mp h)))

theorem lm_quiet_away (g : lm_base Q e o) (nx : ¬ Origin Q x) (q : sx_quiet Q e x) :
    ¬ Aligned Q e x := by
  have ax := lm_axes g
  obtain ⟨sym,zero,⟨_,step⟩,_⟩ := g
  have h := sx_graph sym zero (tr_live sym zero step)
  exact fun a => tr_away ((h.origin _).mp zero) ax
    (fun k => tr_self sym zero step ((sc_transfer h).mpr k))
    (fun z => nx ((h.origin _).mpr z)) ((sc_transfer h).mp q) ((aligned_change h _ _).mp a)

/-- All quiet points share one direction. The bound is only used
    for one motion that actually moves some direction. -/
theorem lm_quiet_line (g : lm_base Q e o) (s : lm_support Q e) (b : lm_bound Q e)
    (qx : sx_quiet Q e x) (qy : sx_quiet Q e y) : Aligned Q x y := by
  rcases lm_quiet_split g x with zx|nx
  · exact total_aligned_flip ⟨x,zero_axis zx,fun _ => Iff.rfl⟩
  rcases lm_quiet_split g y with zy|ny
  · exact ⟨y,zero_axis zy,fun _ => Iff.rfl⟩
  obtain ⟨_,_,p,fe,m,keep⟩ := s
  exact b _ _ p fe m x y (keep x qx) (keep y qy)
    (lm_quiet_away g nx qx) (lm_quiet_away g ny qy)

/-- Moving the middle of a quiet path to the reference direction
    puts both endpoints on the one quiet line there. -/
theorem lm_quiet_path (g : lm_base Q e o) (s : lm_support Q e) (b : lm_bound Q e)
    (ny : ¬ Origin Q y) (yx : sx_quiet Q y x) (yz : sx_quiet Q y z) :
    Aligned Q x z := by
  have ax := lm_axes g
  obtain ⟨_,step⟩ := g.2.2.1
  have zero := g.2.1
  have h := sx_graph g.1 zero (tr_live g.1 zero step)
  obtain ⟨a,_,d,ya,ea⟩ := g.2.2.2.1 y
  have br := ev_bridge g.1 d
  have na : ¬ Origin Q a := fun t => ny ((br.origin ya).mpr t)
  have move {w} (q : sx_quiet Q a w) : sx_quiet Q e w :=
    (sc_transfer h).mpr ((ev_axis_quiet ax ((h.origin _).mp zero)
      ((aligned_change h _ _).mp ea) (fun t => na ((h.origin _).mpr t)) w).mp
      ((sc_transfer h).mp q))
  obtain ⟨u,xu⟩ := br.left x
  obtain ⟨v,zv⟩ := br.left z
  exact four_aligned br.flip xu zv (lm_quiet_line g s b
    (move (sn_move_quiet br ya xu yx)) (move (sn_move_quiet br ya zv yz)))

theorem lm_return (g : lm_base Q e o) (s : lm_support Q e) (b : lm_bound Q e) :
    sx_return Q e := by
  have ax := lm_axes g
  obtain ⟨_,step⟩ := g.2.2.1
  have zero := g.2.1
  have h := sx_graph g.1 zero (tr_live g.1 zero step)
  have rot := sc_orient h (sc_position h g.2.2.2.1)
  have back {w} (nw : ¬ Origin Q w) (q : sx_quiet Q e w) : sx_quiet Q w e :=
    (sc_transfer h).mpr (sc_reverse ((h.origin _).mp zero) ax rot
      (fun z => nw ((h.origin _).mpr z)) ((sc_transfer h).mp q))
  obtain ⟨f,u,_,ef,_,uf,_⟩ := step.2.2.1
  have nf : ¬ Origin Q f := fun z => z u (g.1 u f uf)
  refine ⟨sx_next Q (sx_quiet Q e),fun _ base next => next _ base,
    ⟨f,nf,ef,back nf ef⟩,?_⟩
  rintro z ⟨y,ny,ey,yz⟩
  exact lm_quiet_path g s b ny (back ny ey) yz

#print axioms lm_axes
#print axioms lm_axis_distinct
#print axioms lm_quiet_split
#print axioms lm_quiet_away
#print axioms lm_quiet_line
#print axioms lm_quiet_path
#print axioms lm_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
