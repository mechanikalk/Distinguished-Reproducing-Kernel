import ReturnCoDirection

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

variable {M N : X → X → Prop}
variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}

theorem co_reverse (g : co_stage Q e o) (ny : ¬ Origin Q y)
    (xy : sx_quiet Q x y) : sx_quiet Q y x := by
  obtain ⟨_,step⟩ := g.2.2.1
  have s := sx_graph g.1 g.2.1 (ex_live_e g.1 step)
  exact (sc_transfer s).mpr (sc_reverse ((s.origin _).mp g.2.1) (co_axes g)
    (gr_orient s g.2.2.2.1) (fun z => ny ((s.origin _).mpr z))
    ((sc_transfer s).mp xy))

theorem co_line_test (g : co_stage Q e o) (nx : ¬ Origin Q x) (k : X) :
    (∃ t, Radial Q x t ∧ Q k t) ∨ sx_quiet Q x k := by
  obtain ⟨_,step⟩ := g.2.2.1
  have ne := ex_live_e g.1 step
  have s := sx_graph g.1 g.2.1 ne
  have zero := (s.origin _).mp g.2.1
  have test (z : X) :
      (∃ t, Radial (Links (sx_edges Q e o)) e t ∧ Links (sx_edges Q e o) z t) ∨
      sx_quiet (Links (sx_edges Q e o)) e z :=
    (co_resolve g z).imp (fun ⟨t,rt,zt⟩ => ⟨t,(s.radial _ _).mp rt,(s _ _).mp zt⟩)
      (sc_transfer s).mp
  have rot := gr_orient s g.2.2.2.1
  rcases tr_test zero (fun z => ne ((s.origin _).mpr z)) (co_axes g) rot test
      (fun z => nx ((s.origin _).mpr z)) k with ⟨t,r,u⟩|q
  · exact .inl ⟨_,(s.radial _ _).mpr r,(s _ _).mpr u⟩
  exact .inr ((sc_transfer s).mpr q)

theorem co_along (g : co_stage Q e o) (nx : ¬ Origin Q x)
    (nt : ¬ Origin Q t) (xt : Radial Q x t) (q : sx_quiet Q f x) : sx_quiet Q f t := by
  obtain ⟨_,step⟩ := g.2.2.1
  have s := sx_graph g.1 g.2.1 (ex_live_e g.1 step)
  have rot := gr_orient s g.2.2.2.1
  obtain ⟨M,N,m,tx⟩ := sc_orbit ((s.origin _).mp g.2.1) (co_axes g) rot
    (fun z => nt ((s.origin _).mpr z)) (fun z => nx ((s.origin _).mpr z))
    (total_aligned_flip ⟨_,(s.radial _ _).mp xt,fun _ => Iff.rfl⟩)
  have p := sc_pair_of s m
  intro u ru tu
  obtain ⟨v,uv⟩ := p.2.1.1 u
  obtain ⟨w,rw,row⟩ := (p.2.1.2.2 uv f).mp ⟨_,ru,fun _ => Iff.rfl⟩
  exact q w rw (g.1 _ _ ((row x).mpr (g.1 _ _ ((p.2.2 tx uv).mp tu))))

theorem co_one_line (g : co_stage Q e o) (ek : Q e k)
    (nf : ¬ Origin Q f) (fe : sx_quiet Q f e)
    (pin : ∀ z, sx_quiet Q f z → Q z k → z=e) :
    ∀ z, sx_quiet Q f z → Aligned Q e z := by
  intro x fx
  rcases co_split g x with ox|nx
  · exact ⟨x,zero_axis ox,fun _ => Iff.rfl⟩
  rcases co_line_test g nx k with ⟨t,xt,kt⟩|q
  · have nt : ¬ Origin Q t := fun z => z k (g.1 _ _ kt)
    have te := pin t (co_along g nx nt xt fx) (g.1 _ _ kt)
    exact total_aligned_flip ⟨t,xt,fun _ => te ▸ Iff.rfl⟩
  have nk : ¬ Origin Q k := fun z => z _ (g.1 _ _ ek)
  obtain ⟨M,step⟩ := g.2.2.1
  obtain ⟨y,xy⟩ := step.1.total x
  have se {b} (nb : ¬ Origin Q b) (bx : sx_quiet Q b x) : Same Q b y e :=
    (step.1.compare nb xy step.2.1).mp
      (fun t rt => ⟨fun u => (bx t rt u).elim,fun u => (g.2.1 t u).elim⟩)
  have fy : sx_quiet Q f y := fun t rt u => fe _ rt ((se nf fx t rt).mp u)
  have yk := (se nk (co_reverse g nk q) k (.inl rfl)).mpr ek
  obtain rfl := pin y fy yk
  apply False.elim
  apply nx
  intro t xt
  have nt : ¬ Origin Q t := fun z => z _ (g.1 _ _ xt)
  have xo := (step.1.compare nt xy step.2.1).mpr (fun _ _ => Iff.rfl)
  exact g.2.1 _ ((xo t (.inl rfl)).mp xt)

theorem co_on_line (g : co_stage Q e o) (x y : X)
    (ex : Aligned Q e x) (ey : Aligned Q e y) : Aligned Q x y := by
  rcases co_split g x with ox|nx
  · exact total_aligned_flip ⟨x,zero_axis ox,fun _ => Iff.rfl⟩
  obtain ⟨t,rt,row⟩ := ex
  have eq : x=t := co_distinct g rt (fun z => (row z).symm)
  subst t
  obtain ⟨⟨_,_,m,ex⟩,_⟩ := (g.2.2.2.2 x rt).resolve_left (fun eq => nx (eq.symm ▸ g.2.1))
  exact total_aligned_flip ((m.1.2.2 ex y).mp (total_aligned_flip ey))

/-- Put any live middle label on the reference line. -/
theorem co_turn_quiet (g : co_stage Q e o) (nf : ¬ Origin Q f) :
    ∃ D, Bridge Q Q D ∧ ∀ x u, D x u → (sx_quiet Q f x ↔ sx_quiet Q e u) := by
  obtain ⟨a,D,d,fa,ea⟩ := g.2.2.2.1 f
  have br := d
  have na : ¬ Origin Q a := fun z => nf ((br.origin fa).mpr z)
  obtain ⟨_,step⟩ := g.2.2.1
  have s := sx_graph g.1 g.2.1 (ex_live_e g.1 step)
  refine ⟨D,br,fun x u xu => ?_⟩
  have q : sx_quiet Q f x ↔ sx_quiet Q a u :=
    ⟨sn_move_quiet br fa xu,sn_move_quiet br.flip fa xu⟩
  exact q.trans ((sc_transfer s).trans ((ev_axis_quiet (co_axes g) ((s.origin _).mp g.2.1)
    ((aligned_change s _ _).mp ea) (fun t => na ((s.origin _).mpr t)) u).trans
      (sc_transfer s).symm))

/-- Once a single live middle has only one perpendicular
    direction, transitivity propagates it to every live middle. -/
theorem co_propagate (g : co_stage Q e o) (nf : ¬ Origin Q f)
    (only : ∀ z, sx_quiet Q f z → Aligned Q e z) :
    ∀ z, sx_next Q (sx_quiet Q e) z → Aligned Q e z := by
  obtain ⟨D,d,fd⟩ := co_turn_quiet g nf
  rintro z ⟨y,ny,ey,yz⟩
  obtain ⟨A,r,ay⟩ := co_turn_quiet g ny
  obtain ⟨a,ea⟩ := r.left e
  obtain ⟨b,zb⟩ := r.left z
  obtain ⟨x,xa⟩ := d.right a
  obtain ⟨w,wb⟩ := d.right b
  have fx := (fd _ _ xa).mpr ((ay _ _ ea).mp (co_reverse g ny ey))
  have fw := (fd _ _ wb).mpr ((ay _ _ zb).mp yz)
  exact four_aligned r.flip ea zb (four_aligned d xa wb
    (co_on_line g _ _ (only x fx) (only w fw)))

theorem co_one_time (g : co_stage Q e o) {S : X → Prop}
    (r : sx_layer Q e S) (se : S e) (ek : Q e k)
    (pin : ∀ z, S z → Q z k → z=e) :
    ∀ z, sx_next Q (sx_quiet Q e) z → Aligned Q e z := by
  obtain ⟨_,step⟩ := g.2.2.1
  obtain ⟨f,nf,fe,incl⟩ := er_last r (ex_live_e g.1 step) se
  exact co_propagate g nf (co_one_line g ek nf fe (fun z q => pin z (incl z q)))

#print axioms co_reverse
#print axioms co_line_test
#print axioms co_along
#print axioms co_one_line
#print axioms co_on_line
#print axioms co_turn_quiet
#print axioms co_propagate
#print axioms co_one_time
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
