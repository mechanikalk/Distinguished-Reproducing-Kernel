import DualChartRoot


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

/-- Conjugating the left scale law gives the right law for fixed scalars. -/
theorem dc_right (p : Spine Q e f o) (ab : Abelian Q e f)
    (sc : ProjectiveScale Q e b y v) (fb : Adjoint Q e f b b)
    (xy : Projective.pairing Q e x y h) (mul : Times Q e f b h c) :
    Projective.pairing Q e x v c := by
  obtain ⟨_,_,yx,_⟩ := pair_value p y x
  obtain ⟨_,m⟩ := p.product sc.1 yx.1
  have vx := scale_pairing_left p sc yx m
  obtain ⟨_,_,xv,_⟩ := pair_value p x v
  have eq := adjoint_unique p (pair_hermitian p vx xv)
    (fb.product p (pair_hermitian p yx xy) m (ab mul))
  exact eq ▸ xv

theorem dc_gram (p : Spine Q e f o) (ab : Abelian Q e f)
    (sx : ProjectiveScale Q e a u x) (sy : ProjectiveScale Q e b v y)
    (fb : Adjoint Q e f b b) (uv : Projective.pairing Q e u v h)
    (m : Times Q e f a b t) (th : Times Q e f t h c) :
    Projective.pairing Q e x y c := by
  obtain ⟨_,bh⟩ := p.product sy.1 uv.1
  exact scale_pairing_left p sx (dc_right p ab sy fb uv bh) (mul_chain p m bh th)

/-- The diagonal pairing of the normalized point is exactly compact quadrance. -/
theorem dc_ratio (r : ReturnsAt K e f o) (rx : dc_root (Links K) e x a)
    (sx : ProjectiveScale (Links K) e a u x) (uu : Projective.pairing (Links K) e u u b)
    (met : Projective.metric (Links K) e true o x c t) : b=c := by
  obtain ⟨p,anc,ab,_⟩ := geometry r
  obtain ⟨_,_,hx,_⟩ := form_value p true x x
  obtain ⟨sa,aa⟩ := (dc_root_iff r hx).mp rx
  have wt := (base_spread p anc hx).mp ⟨c,met⟩
  obtain ⟨n,xx,_⟩ := hx
  obtain ⟨_,wb⟩ := p.product (product_axis aa) uu.1
  obtain rfl := pair_unique p (dc_gram p ab sx sx (norm_square_fixed p sa) uu aa wb) xx
  obtain ⟨_,_,ntq⟩ := compact_ratio p anc (unit_central ab) xx met
  exact p.incidence.rays.single (p.associate (ab wb) wt (p.unit_right uu.1)) ntq

theorem dc_image (r : ReturnsAt K e f o) (g : dc_map (Links K) e x u) :
    UnitInterior (Links K) u ∧ ∀ z, K x x z ↔ Dual (Links K) e false u u z := by
  obtain ⟨p,anc,_⟩ := geometry r
  obtain ⟨a,rx,sx⟩ := g
  obtain ⟨_,_,met,_⟩ := (signed_domains p anc o x).1
  obtain ⟨_,_,uu,_⟩ := pair_value p u u
  obtain rfl := dc_ratio r rx sx uu met
  obtain ⟨_,_,kx,_⟩ := Release.rises r x
  exact ⟨(rg_image r kx met uu).1,fun _ => rg_same r met uu⟩

#print axioms dc_right
#print axioms dc_gram
#print axioms dc_ratio
#print axioms dc_image
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
