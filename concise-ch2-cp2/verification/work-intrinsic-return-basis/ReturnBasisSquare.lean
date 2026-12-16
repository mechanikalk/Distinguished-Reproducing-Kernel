import ReturnBasisWalk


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

/-- Only two edges of the repeated motion need to be observed.
    The other two use an arbitrary successful frame through b. -/
def rb_square (Q : X → X → Prop) (e o : X) :=
  ∀ a b, Radial Q e a → Radial Q e b → a=o ∨ b=o ∨
    ∃ H J U V t v z, sc_pair Q H J ∧ sc_pair Q U V ∧ U e b ∧ U a z ∧
      H e t ∧ H t a ∧ H b v ∧ H v z

theorem rb_shorten (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (ne : ¬ Origin Q e) (step : sx_step Q e o) (h : rb_local Q e o) :
    rb_square Q e o := by
  obtain ⟨f,nf,ef⟩ := sx_live ne (rb_return zero ne h)
  obtain ⟨fe,away⟩ := sx_reverse sym zero step ef nf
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

theorem rb_axis (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o) (ne : ¬ Origin Q e)
    (h : rb_local Q e o) : DistinctAxis Q e := by
  intro x y rx row
  rcases rb_target ne h rx with eq|⟨_,pin⟩
  · subst x
    have s := sx_graph sym zero ne
    exact (rb_orbit sym zero ne h).pin (fun z => ne ((s.origin _).mpr z))
      ((s.origin _).mp (fun t q => zero _ ((row t).mp q)))
  exact pin y fun t => (row t).symm

theorem rb_commute (p : Spine Q e f o) (h : rb_square Q e o) : Abelian Q e f := by
  intro a b d ab
  obtain ⟨ra,rb⟩ := product_axes ab
  rcases h a b ra rb with eq|eq|⟨_,_,_,_,_,_,_,m,n,eb,az,et,ta,bv,vz⟩
  · subst a
    obtain rfl := p.incidence.rays.single ab (p.times_zero_left rb)
    exact p.times_zero_right rb
  · subst b
    obtain rfl := p.incidence.rays.single ab (p.times_zero_right ra)
    exact p.times_zero_left ra
  have eq := p.incidence.rays.single ab (sc_product p (sc_double m)
    ⟨_,et,ta⟩ rb ⟨_,bv,vz⟩)
  exact eq.symm ▸ sc_product p n eb ra az

theorem rb_roots (p : Spine Q e f o) (h : rb_square Q e o) (ra : Radial Q e a) :
    ∃ t, Times Q e f t t a := by
  rcases h a a ra ra with eq|eq|⟨_,_,_,_,_,_,_,m,_,_,_,et,ta,_⟩
  · subst a
    exact ⟨_,p.times_zero_left (zero_axis p.origin)⟩
  · subst a
    exact ⟨_,p.times_zero_left (zero_axis p.origin)⟩
  exact ⟨_,sc_product p m et ((p.aligned_axis _).mp (m.1.aligned et)) ta⟩

#print axioms rb_square
#print axioms rb_shorten
#print axioms rb_axis
#print axioms rb_commute
#print axioms rb_roots
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
