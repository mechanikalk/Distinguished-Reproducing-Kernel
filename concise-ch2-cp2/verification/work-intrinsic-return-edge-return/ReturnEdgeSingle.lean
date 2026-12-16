import ReturnEdgePairs
import ReturnEdgeStage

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

variable {Φ : (X → Prop) → X → Prop} {Ω : (X → X → Prop) → X → X → Prop}

theorem er_reverse (g : er_stage Q e o) (ny : ¬ Origin Q y)
    (xy : sx_quiet Q x y) : sx_quiet Q y x := by
  obtain ⟨_,step⟩ := g.2.2.1
  have s := sx_graph g.1 g.2.1 (ex_live_e g.1 step)
  exact (sc_transfer s).mpr (sc_reverse ((s.origin _).mp g.2.1) (er_axes g)
    (sc_orient s (sc_position s g.2.2.2.1)) (fun z => ny ((s.origin _).mpr z))
    ((sc_transfer s).mp xy))

theorem er_line_test (g : er_stage Q e o) (nx : ¬ Origin Q x) (k : X) :
    (∃ t, Radial Q x t ∧ Q k t) ∨ sx_quiet Q x k := by
  obtain ⟨_,step⟩ := g.2.2.1
  have ne := ex_live_e g.1 step
  have s := sx_graph g.1 g.2.1 ne
  have zero := (s.origin _).mp g.2.1
  have test (z : X) :
      (∃ t, Radial (Links (sx_edges Q e o)) e t ∧ Links (sx_edges Q e o) z t) ∨
      sx_quiet (Links (sx_edges Q e o)) e z :=
    (er_resolve g z).imp (fun ⟨t,rt,zt⟩ => ⟨t,(s.radial _ _).mp rt,(s _ _).mp zt⟩)
      (sc_transfer s).mp
  have rot := sc_orient s (sc_position s g.2.2.2.1)
  rcases tr_test zero (fun z => ne ((s.origin _).mpr z)) (er_axes g) rot test
      (fun z => nx ((s.origin _).mpr z)) k with ⟨t,r,u⟩|q
  · exact .inl ⟨_,(s.radial _ _).mpr r,(s _ _).mpr u⟩
  exact .inr ((sc_transfer s).mpr q)

theorem er_along (g : er_stage Q e o) (nx : ¬ Origin Q x)
    (nt : ¬ Origin Q t) (xt : Radial Q x t) (q : sx_quiet Q f x) : sx_quiet Q f t := by
  obtain ⟨_,step⟩ := g.2.2.1
  have s := sx_graph g.1 g.2.1 (ex_live_e g.1 step)
  have rot := sc_orient s (sc_position s g.2.2.2.1)
  obtain ⟨M,N,m,tx⟩ := sc_orbit ((s.origin _).mp g.2.1) (er_axes g) rot
    (fun z => nt ((s.origin _).mpr z)) (fun z => nx ((s.origin _).mpr z))
    (total_aligned_flip ⟨_,(s.radial _ _).mp xt,fun _ => Iff.rfl⟩)
  have p := sc_pair_of s m
  intro u ru tu
  obtain ⟨v,uv⟩ := p.2.1.1 u
  obtain ⟨w,rw,row⟩ := (p.2.1.2.2 uv f).mp ⟨_,ru,fun _ => Iff.rfl⟩
  exact q w rw (g.1 _ _ ((row x).mpr (g.1 _ _ ((p.2.2 tx uv).mp tu))))

theorem er_one_line (g : er_stage Q e o) (ek : Q e k)
    (nf : ¬ Origin Q f) (fe : sx_quiet Q f e)
    (pin : ∀ z, sx_quiet Q f z → Q z k → z=e) :
    ∀ z, sx_quiet Q f z → Aligned Q e z := by
  intro x fx
  rcases er_split g x with ox|nx
  · exact ⟨x,zero_axis ox,fun _ => Iff.rfl⟩
  rcases er_line_test g nx k with ⟨t,xt,kt⟩|q
  · have nt : ¬ Origin Q t := fun z => z k (g.1 _ _ kt)
    have te := pin t (er_along g nx nt xt fx) (g.1 _ _ kt)
    exact total_aligned_flip ⟨t,xt,fun _ => te ▸ Iff.rfl⟩
  have nk : ¬ Origin Q k := fun z => z _ (g.1 _ _ ek)
  obtain ⟨M,step⟩ := g.2.2.1
  obtain ⟨y,xy⟩ := step.1.total x
  have se {b} (nb : ¬ Origin Q b) (bx : sx_quiet Q b x) : Same Q b y e :=
    (step.1.compare nb xy step.2.1).mp
      (fun t rt => ⟨fun u => (bx t rt u).elim,fun u => (g.2.1 t u).elim⟩)
  have fy : sx_quiet Q f y := fun t rt u => fe _ rt ((se nf fx t rt).mp u)
  have yk := (se nk (er_reverse g nk q) k (.inl rfl)).mpr ek
  obtain rfl := pin y fy yk
  apply False.elim
  apply nx
  intro t xt
  have nt : ¬ Origin Q t := fun z => z _ (g.1 _ _ xt)
  have xo := (step.1.compare nt xy step.2.1).mpr (fun _ _ => Iff.rfl)
  exact g.2.1 _ ((xo t (.inl rfl)).mp xt)


/-- A single old entry singles out the reference among second
    endpoints. It forces all of them onto the reference line. -/
theorem er_one (g : er_stage Q e o) (ek : Q e k)
    (pin : ∀ z, sx_next Q (sx_quiet Q e) z → Q z k → z=e) :
    ∀ z, sx_next Q (sx_quiet Q e) z → Aligned Q e z := by
  rintro z ⟨f,nf,ef,fz⟩
  exact er_one_line g ek nf (er_reverse g nf ef) (fun x fx => pin x ⟨f,nf,ef,fx⟩) z fz

theorem er_only_pair (g : lm_base Q e o) (c : er_match Q e e e) :
    ∀ z, sx_next Q (sx_quiet Q e) z → Aligned Q e z := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,r,_,_,_,p,_,su,uk,_⟩ := c
  have eq := (er_pin r p su uk).1
  obtain ⟨_,ie,step,pin⟩ := p
  exact er_one (er_stage_of g) (eq ▸ uk) fun z path => pin z (er_invariant g r ie step z path)

#print axioms er_reverse
#print axioms er_line_test
#print axioms er_along
#print axioms er_one_line
#print axioms er_one
#print axioms er_only_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
