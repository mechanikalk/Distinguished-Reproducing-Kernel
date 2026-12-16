import ReturnLanguageSolution
import ReturnLanguageGap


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

/-- A nontrivial unit cube root and its adjoint sum to minus one.
    Multiplication by n gives the shifted trace directly. -/
theorem dg_twist_sum (p : Spine Q e f o) (ab : Abelian Q e f)
    (ne : z≠e) (ce : Cube Q e z e) (zt : Times Q e f z t e)
    (zn : Times Q e f z k a) (tn : Times Q e f t k b) :
    ∃ w, Plus Q e f a b w ∧ Plus Q e f w k o := by
  have op := Seed.moves p.incidence p.moves
  obtain ⟨j,l,zz,jz,le⟩ := contact_three_sum p ab (product_axes zt).1 ne ce
  have mul := p.incidence.projective_times p.moves
  obtain ⟨_,sq,cu⟩ := ce
  obtain rfl := p.incidence.rays.single ((mul _ _ _).mp sq) zz
  have nz := (live_factors p ((mul _ _ _).mpr zt) p.unit).1
  obtain rfl := p.cancel_right nz ((mul _ _ _).mp cu) (ab zt)
  have rk := (product_axes zn).2
  obtain ⟨_,lk⟩ := p.product jz.1 rk
  exact ⟨_,p.right_dist (op.commute p.origin jz) zn tn lk,
    p.right_dist le lk (p.unit_left rk) (p.times_zero_left rk)⟩

/-- In a false compact match the squared magnitude of a differs
    from d² by precisely three copies of the shifted label 1+d. -/
theorem dg_surplus (r : ReturnsAt K e f o)
    (xy : K x y u) (de : K d e u)
    (pair : Projective.pairing (Links K) e x y a)
    (fa : Adjoint (Links K) e f a b) (fd : Adjoint (Links K) e f d d)
    (prod : Times (Links K) e f a b c) (dd : Times (Links K) e f d d k)
    (bad : a≠d) :
    ∃ n l g, Plus (Links K) e f e d n ∧ Plus (Links K) e f n n l ∧
      Plus (Links K) e f l n g ∧ Plus (Links K) e f k g c := by
  obtain ⟨p,_,ab,_⟩ := geometry r
  have op := Seed.moves p.incidence p.moves
  obtain ⟨m,n,z,t,ea,ed,zn,ne,ce,adj,zt,_⟩ := nx_cubic_twist r xy de pair fd.1 fa.radial bad
  obtain ⟨_,nt⟩ := p.product ed.1 adj.1
  obtain ⟨_,eb⟩ := op.sum_exists p.origin (a:=e) (.inl rfl) fa.1
  have fn := (adjoint_unit p).add p fd ed ed
  obtain rfl := adjoint_unique p (adj.product p fn zn nt) ((adjoint_unit p).add p fa ea eb)
  obtain ⟨s,mm,sn⟩ := dg_twist_sum p ab ne ce zt zn (ab nt)
  obtain ⟨i,tr⟩ := op.sum_exists p.origin fa.radial fa.1
  obtain ⟨j,twice⟩ := op.sum_exists p.origin fd.1 fd.1
  obtain ⟨_,ic⟩ := op.sum_exists p.origin tr.1 (product_axis prod)
  have jk := nx_cubic_sum r xy de pair fa fd prod dd tr twice ic
  obtain ⟨_,ee⟩ := op.sum_exists p.origin (a:=e) (.inl rfl) (.inl rfl)
  obtain ⟨l,nn⟩ := op.sum_exists p.origin ed.1 ed.1
  obtain ⟨g,ln⟩ := op.sum_exists p.origin nn.1 ed.1
  have is' := p.plus_medial tr ee (op.commute p.origin ea) (op.commute p.origin eb) mm
  have two := p.plus_medial ee twice ed ed nn
  obtain ⟨_,sj⟩ := op.sum_exists p.origin mm.1 twice.1
  have il := add_chain p is' two sj
  obtain ⟨_,sum⟩ := op.sum_exists p.origin sj.1 ed.1
  obtain rfl := p.plus_assoc (op.commute p.origin sj) sn sum (op.plus_zero twice.1 p.origin)
  have ig := add_chain p il ln sum
  obtain ⟨_,gk⟩ := op.sum_exists p.origin ln.1 (product_axis dd)
  have eq := op.cancel p.origin (add_chain p ig gk jk) ic
  exact ⟨n,l,g,ed,nn,ln,op.commute p.origin (eq ▸ gk)⟩

#print axioms dg_twist_sum
#print axioms dg_surplus
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
