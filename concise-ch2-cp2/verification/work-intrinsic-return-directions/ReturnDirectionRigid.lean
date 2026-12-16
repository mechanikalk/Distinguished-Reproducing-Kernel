import ReturnInteriorFixed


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
variable {q : X}

/-- Every nonidentity cube root is one of a given complementary pair.
    The trace is minus one and the product is one. -/
theorem dr_roots (p : Spine Q e f o) (ab : Abelian Q e f)
    (nx : x≠e) (cx : Cube Q e x e) (xy : Times Q e f x y e)
    (nu : u≠e) (cu : Cube Q e u e) (uv : Times Q e f u v e) :
    u=x ∨ u=y := by
  have op := Seed.moves p.incidence p.moves
  obtain ⟨_,s,t⟩ := dg_twist_sum p ab nx cx xy (p.unit_right (product_axes xy).1)
    (p.unit_right (product_axes xy).2)
  obtain ⟨_,s',t'⟩ := dg_twist_sum p ab nu cu uv (p.unit_right (product_axes uv).1)
    (p.unit_right (product_axes uv).2)
  obtain rfl := op.cancel p.origin (op.commute p.origin t) (op.commute p.origin t')
  rcases nx_unordered p ab uv xy s' s with a|b
  · exact .inl a.1
  exact .inr b.1

/-- When two samples have the same twist, it multiplies their difference. -/
theorem dr_difference (p : Spine Q e f o)
    (xd : Plus Q e f x d u) (yb : Plus Q e f y b v)
    (ex : Plus Q e f e x m) (ey : Plus Q e f e y n) (qn : Times Q e f q n m)
    (eu : Plus Q e f e u l) (ev : Plus Q e f e v k) (qk : Times Q e f q k l) :
    Times Q e f q b d := by
  have op := Seed.moves p.incidence p.moves
  have plus := p.incidence.projective_plus p.moves
  have rb := ((plus _ _ _).mpr yb).2.1
  obtain ⟨_,nb⟩ := op.sum_exists p.origin ey.1 rb
  obtain rfl := p.plus_assoc ey yb nb ev
  obtain ⟨_,qb⟩ := p.product (product_axes qn).1 rb
  obtain ⟨_,md⟩ := op.sum_exists p.origin ex.1 ((plus _ _ _).mpr xd).2.1
  obtain rfl := p.plus_assoc ex xd md eu
  exact op.cancel p.origin (p.left_dist nb qn qb qk) md ▸ qb

/-- A twist of the shifted value cannot also multiply the unshifted
    value unless it fixes the unit. -/
theorem dr_no_twist (p : Spine Q e f o)
    (ex : Plus Q e f e x m) (ey : Plus Q e f e y n) (qn : Times Q e f q n m)
    (qy : Times Q e f q y x) : q=e := by
  have op := Seed.moves p.incidence p.moves
  have sum := p.left_dist ey (p.unit_right (product_axes qn).1) qy qn
  exact op.cancel p.origin (op.commute p.origin sum) (op.commute p.origin ex)

/-- Multiplication by two and three on the recovered scalar axis. -/
theorem dr_scales (p : Spine Q e f o)
    (ee : Plus Q e f e e d) (de : Plus Q e f d e h)
    (xx : Plus Q e f x x u) (ux : Plus Q e f u x s) :
    Times Q e f x d u ∧ Times Q e f x h s := by
  have op := Seed.moves p.incidence p.moves
  have rx := ((p.incidence.projective_plus p.moves _ _ _).mpr xx).1
  obtain ⟨_,xd⟩ := p.product rx ee.1
  obtain ⟨_,xh⟩ := p.product rx de.1
  have xe := p.unit_right rx
  obtain rfl := op.single p.origin (p.left_dist ee xe xe xd) xx
  exact ⟨xd,op.single p.origin (p.left_dist de xd xe xh) ux ▸ xh⟩

/-- Three samples on a scalar ray recover the argument of the compact
    shifted cubic. A false match at each sample would force a repeated
    nonidentity cubic twist, contradicting the common unit offset. -/
theorem dr_rigid (r : ReturnsAt K e f o)
    (xx : Plus (Links K) e f x x u) (yy : Plus (Links K) e f y y v)
    (ux : Plus (Links K) e f u x s) (vy : Plus (Links K) e f v y t)
    (first : K x e a) (first' : K y e a)
    (second : K u e b) (second' : K v e b)
    (third : K s e c) (third' : K t e c) : x=y := by
  obtain ⟨p,anc,ab,_⟩ := geometry r
  have op := Seed.moves p.incidence p.moves
  have plus := p.incidence.projective_plus p.moves
  have rx := ((plus _ _ _).mpr xx).1
  have ry := ((plus _ _ _).mpr yy).1
  rcases axis_split p rx ry with eq|bad
  · exact eq
  have re : Radial (Links K) e e := .inl rfl
  obtain ⟨_,ee⟩ := op.sum_exists p.origin re re
  obtain ⟨_,de⟩ := op.sum_exists p.origin ee.1 re
  have nd := norm_sum_live p (unit_square p) (unit_square p) p.unit ee
  have nh := norm_sum_live p (square_sum p anc (unit_square p) (unit_square p) ee)
    (unit_square p) nd de
  obtain ⟨xd,xh⟩ := dr_scales p ee de xx ux
  obtain ⟨yd,yh⟩ := dr_scales p ee de yy vy
  have twice : u≠v := fun h => bad (p.cancel_right nd (h ▸ xd) yd)
  have thrice : s≠t := fun h => bad (p.cancel_right nh (h ▸ xh) yh)
  obtain ⟨_,_,q,_,ex,ey,q₁,nq,cq,_,qa,_⟩ :=
    nx_cubic_twist r first first' (p.unit_pair rx) ry rx bad
  obtain ⟨_,_,j,_,eu,ev,j₂,nj,cj,_,jb,_⟩ :=
    nx_cubic_twist r second second' (p.unit_pair xx.1) yy.1 xx.1 twice
  obtain ⟨_,_,k,_,es,et,k₃,nk,ck,_,kc,_⟩ :=
    nx_cubic_twist r third third' (p.unit_pair ux.1) vy.1 ux.1 thrice
  apply False.elim
  rcases dr_roots p ab nq cq qa nj cj jb with jq|ja
  · have qy := dr_difference p xx yy ex ey q₁ eu ev (jq ▸ j₂)
    exact nq (dr_no_twist p ex ey q₁ qy)
  rcases dr_roots p ab nq cq qa nk ck kc with kq|ka
  · have qv := dr_difference p (op.commute p.origin ux) (op.commute p.origin vy)
      ex ey q₁ es et (kq ▸ k₃)
    obtain ⟨_,qy⟩ := p.product (product_axes qa).1 ry
    have eq := p.cancel_right nd (p.associate qy yd qv) xd
    exact nq (dr_no_twist p ex ey q₁ (eq ▸ qy))
  have kj := ka.trans ja.symm
  have jy := dr_difference p ux vy eu ev j₂ es et (kj ▸ k₃)
  exact nj (dr_no_twist p eu ev j₂ (mul_chain p jy yd xd))

#print axioms dr_roots
#print axioms dr_difference
#print axioms dr_no_twist
#print axioms dr_scales
#print axioms dr_rigid
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
