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

local notation "L" => Links K

/-- Compensate a potential change of scale by a centered motion.
    Only the input to M is changed. The correcting action carries
    the reference origin to itself and realizes a transverse contact. -/
theorem uf_compensate (ho : Origin L o) (ne : ¬ Origin L e)
    (ax : AxisOrbit K e o) (rot : Orient K e)
    (test : ∀ z, (∃ t, Radial L e t ∧ L z t) ∨ sx_quiet L e z)
    (m : Generation.Parallel L M) (oe : M o e)
    (nf : ¬ Origin L f) (ef : sx_quiet L e f) (xf : L x f) :
    ∃ U V y, LinkedPair K U V ∧ U o o ∧ Chain U M x y ∧ L y f := by
  obtain ⟨b,bx⟩ := m.onto x
  have pos : ¬ sx_quiet L f b := by
    intro q
    have s : Same L f o b :=
      fun t r => ⟨fun h => (ho t h).elim,fun h => (q t r h).elim⟩
    exact sc_reverse ho ax rot nf ef f (.inl rfl)
      (((m.compare nf oe bx).mp s f (.inl rfl)).mpr xf)
  obtain ⟨t,r,bt⟩ := (tr_test ho ne ax rot test nf b).resolve_right pos
  have nt : ¬ Origin L t := fun h => h _ (links_swap bt)
  have p := sc_orbit ho ax rot nf nt ⟨t,r,fun _ => Iff.rfl⟩
  obtain ⟨V,U,d,ft⟩ := id p
  obtain ⟨z,xz⟩ := d.2.1.1 x
  obtain ⟨y,zy⟩ := m.total z
  have zt := (d.swap.link xz ft).mp xf
  have bz := (cm_partner_same p b z).mp (rb_shift_meet (fun _ _ => links_swap) bt zt)
  obtain ⟨w,ow⟩ := d.2.1.1 o
  have oo : U o o := ax.pin ne ((d.swap.zero ow).mp ho) ▸ ow
  exact ⟨U,V,y,d.swap,oo,⟨z,xz,zy⟩,((m.compare nf bx zy).mp bz f (.inl rfl)).mp xf⟩

theorem uf_slide_unit (g : gr_base Q e o M) (nf : ¬ Origin Q f) (ef : sx_quiet Q e f) :
    ∃ U V, sc_pair Q U V ∧ U o o ∧ Chain U M o e ∧ Slide Q f (Chain U M) := by
  obtain ⟨zero,_,_⟩ := gr_origin g
  have ne := ex_live_e g.1 g.2.1
  have s := sx_graph g.1 zero ne
  have loc := gr_local g
  have ax := gr_axes g.1 zero ne loc
  have rot := gr_orient s g.2.2.2.1
  have z := (s.origin o).mp zero
  have live := fun h => ne ((s.origin e).mpr h)
  have n := fun h => nf ((s.origin f).mpr h)
  have q := (sc_transfer s).mp ef
  have self : ¬ sx_quiet Q e e :=
    fun v => zero e (((ex_contact g.1 g.2.1 loc.1).2 _ _ g.2.1.2.1).mpr v)
  have test (k : X) : (∃ t, Radial (Links (sx_edges Q e o)) e t ∧
      Links (sx_edges Q e o) k t) ∨ sx_quiet (Links (sx_edges Q e o)) e k :=
    (ex_decide g.1 g.2.1 loc.1 k).imp (fun ⟨t,r,h⟩ =>
      ⟨t,(s.radial _ _).mp r,(s _ _).mp h⟩) (sc_transfer s).mp
  obtain ⟨a,ae⟩ := (ex_contact g.1 g.2.1 loc.1).1
  obtain ⟨x,xf⟩ := tr_filled z ax rot ((s _ _).mp (g.1 _ _ ae)) n
  have p := parallel_under s g.2.1.1
  obtain ⟨U,V,y,d,oo,xy,yf⟩ := uf_compensate z live ax rot test p g.2.1.2.1 n q xf
  have oe : Chain U M o e := ⟨o,oo,g.2.1.2.1⟩
  have slide := tr_slide z live ax rot (tr_layers s loc.1) (fun v => self ((sc_transfer s).mpr v))
    (chain_parallel d.parallel p) oe test q xy xf yf
  exact ⟨U,V,sc_pair_of s d,oo,oe,bn_move_slide s.reverse slide⟩

#print axioms uf_compensate
#print axioms uf_slide_unit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
