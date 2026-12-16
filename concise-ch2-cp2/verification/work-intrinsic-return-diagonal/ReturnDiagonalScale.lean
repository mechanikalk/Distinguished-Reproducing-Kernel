import ReturnDiagonalLarge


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

/-- A square root of the opposite label becomes a square root of
    the original label after multiplication by a root of minus one. -/
theorem dg_unsign (p : Spine Q e f o) (ab : Abelian Q e f)
    (neg : Plus Q e f e m o) (ii : Times Q e f i i m)
    (opp : Plus Q e f w a o) (vv : Times Q e f v v a) :
    ∃ l, Times Q e f l l w := by
  obtain ⟨l,iv⟩ := p.product (product_axes ii).1 (product_axes vv).1
  obtain ⟨z,ma⟩ := p.product (product_axis ii) (product_axis vv)
  have rw := ((p.incidence.projective_plus p.moves _ _ _).mpr opp).1
  have wz := opposite_factors p neg opp (p.unit_left rw) ma
  exact ⟨l,product_rectangle p ab iv iv ii vv (wz.symm ▸ ma)⟩

/-- A root of (x t²)³ supplies a root of x. First divide out the
    extra copy of x t², then divide the resulting root by t. -/
theorem dg_unscale (p : Spine Q e f o) (ab : Abelian Q e f)
    (nx : ¬ Origin Q x) (nt : ¬ Origin Q t) (tt : Times Q e f t t u)
    (xu : Times Q e f x u a) (aw : Cube Q e a w) (vv : Times Q e f v v w) :
    ∃ z, Times Q e f z z x := by
  have nu := p.product_nonzero nt nt tt
  obtain ⟨_,aa,ca⟩ := aw
  have mul := p.incidence.projective_times p.moves
  obtain ⟨_,yy⟩ := cl_divide p ab (product_axis xu) (p.product_nonzero nx nu xu)
    ((mul _ _ _).mp aa) ((mul _ _ _).mp ca) vv
  obtain ⟨z,rz,zt,_⟩ := p.divide_right (product_axes tt).1 nt (product_axes yy).1
  obtain ⟨_,zz⟩ := p.product rz rz
  have sq := product_rectangle p ab zz tt zt zt yy
  exact ⟨z,p.cancel_right nu sq xu ▸ zz⟩

/-- Testing only fixed inputs with cubed readings beyond one
    represented bound suffices. The scaling is chosen separately
    for each input using the partial order on squared norms. -/
theorem dg_scale (r : ReturnsAt K e f o) (sb : SquareValue (Links K) e f b)
    (neg : Plus (Links K) e f e m o) (ii : Times (Links K) e f i i m)
    (test : ∀ x d k z, Adjoint (Links K) e f x x → Cube (Links K) e x d →
      Times (Links K) e f b b k → Times (Links K) e f d d z → ¬ NormBelow (Links K) e f z k →
      (∃ v, Times (Links K) e f v v d) ∨
        (∃ n v, Plus (Links K) e f d n o ∧ Times (Links K) e f v v n)) :
    cl_full K := by
  obtain ⟨p,anc,ab,_⟩ := geometry r
  apply (sy_roots r).mp
  intro x fx
  rcases p.split fx.1 with z|nx
  · obtain rfl := p.pin z
    exact ⟨_,p.times_zero_left fx.1⟩
  obtain ⟨c,xx⟩ := p.product fx.1 fx.1
  obtain ⟨d,cx⟩ := p.product (product_axis xx) fx.1
  have mul := p.incidence.projective_times p.moves
  have xd : Cube (Links K) e x d := ⟨c,(mul _ _ _).mpr xx,(mul _ _ _).mpr cx⟩
  have fd := (fx.product p fx xx xx).product p fx cx (ab cx)
  have nd := p.product_nonzero (p.product_nonzero nx nx xx) nx cx
  have rb := (norm_square_fixed p sb).1
  obtain ⟨k,bb⟩ := p.product rb rb
  obtain ⟨t,u,v,w,z,ft,nt,tt,uv,dv,ww,large⟩ := dg_large p anc ab fd nd sb bb
  obtain ⟨a,xu⟩ := p.product fx.1 (product_axis tt)
  have fa := fx.product p (ft.product p ft tt tt) xu (ab xu)
  have aw := Range.cube_pair p ab xd uv xu dv
  have root : ∃ y, Times (Links K) e f y y w := by
    rcases test a w k z fa aw bb ww large with h|⟨_,_,opp,sq⟩
    · exact h
    exact dg_unsign p ab neg ii opp sq
  obtain ⟨_,yy⟩ := root
  exact dg_unscale p ab nx nt tt xu aw yy

#print axioms dg_unsign
#print axioms dg_unscale
#print axioms dg_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
