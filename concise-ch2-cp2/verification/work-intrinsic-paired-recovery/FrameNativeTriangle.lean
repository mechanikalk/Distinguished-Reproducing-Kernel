import FrameNativeReturn

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SignedFrame
open Seed Direction Generation Continuity AreaLaw
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Radial Plus Times Grid Origin)
open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open PencilMoves (product_axis zero_axis)
open Release RayCycle

variable {X : Type} {K : X → X → X → Prop} {e f o : X}
variable {Q : X → X → Prop} {a b c d i j k t u v w x y z : X}
variable {r s m n l g : X}

/-- Every live point occurs on a compact triangle. Move it to a
    nonzero point a of the first axis. Use the grid points (b,1)
    and (b,c) with b a† = -1 and b b† + c = -1. -/
theorem signed_old_triangle (p : Spine Q e f o) (anc : Anchor Q e)
    (nx : ¬ Origin Q x) : ∃ y z, Q x y ∧ Q x z ∧ Q y z := by
  obtain ⟨_,a,br,xa,ra⟩ := p.orbits.transitive x
  have na : ¬ Origin Q a := fun z => nx ((br.origin xa).mpr z)
  have op := Seed.moves p.incidence p.moves
  have re : Radial Q e e := .inl rfl
  obtain ⟨n,en⟩ := op.solve p.origin re (zero_axis p.origin)
  have rn := ((p.incidence.projective_plus p.moves _ _ _).mpr en).2.1
  have en' := (anchor_edge p.incidence p.moves anc rn).mpr ⟨o,p.origin,en⟩
  obtain ⟨_,aj⟩ := adjoint_exists p ra
  obtain ⟨b,rb,ba,_⟩ := p.divide_right aj.1 (aj.live p na) rn
  obtain ⟨_,bj⟩ := adjoint_exists p rb
  obtain ⟨_,bb⟩ := p.product rb bj.1
  obtain ⟨c,sum⟩ := op.solve p.origin (product_axis bb) rn
  have rc := ((p.incidence.projective_plus p.moves _ _ _).mpr sum).2.1
  obtain ⟨v,gv⟩ := p.incidence.make p.moves rb re
  obtain ⟨w,gw⟩ := p.incidence.make p.moves rb rc
  have va := pair_grid p gv (p.row_zero ra) aj (adjoint_zero p) ba
    (p.times_zero_right re) (op.plus_zero rn p.origin)
  have wa := pair_grid p gw (p.row_zero ra) aj (adjoint_zero p) ba
    (p.times_zero_right rc) (op.plus_zero rn p.origin)
  have wv := pair_grid p gw gv bj (adjoint_unit p) bb (p.unit_right rc) sum
  obtain ⟨y,yv⟩ := br.right v
  obtain ⟨z,zw⟩ := br.right w
  exact ⟨y,z,p.symmetric ((br.edge yv xa).mpr ((pair_hit p va).mpr en')),
    p.symmetric ((br.edge zw xa).mpr ((pair_hit p wa).mpr en')),
    p.symmetric ((br.edge zw yv).mpr ((pair_hit p wv).mpr en'))⟩

theorem signed_link_value (p : Spine Q e f o) (anc : Anchor Q e)
    (xy : Q x y) (uv : Q u v) (xu : Projective.pairing Q e x y n) :
    Projective.pairing Q e u v n := by
  obtain ⟨_,_,pair,_⟩ := pair_value p u v
  have neg {x y n : X} (h : Q x y) (k : Projective.pairing Q e x y n) :
      Plus Q e f e n o := by
    obtain ⟨_,z,s⟩ := (anchor_edge p.incidence p.moves anc k.1).mp ((pair_hit p k).mp h)
    exact p.pin z ▸ s
  exact (Seed.moves p.incidence p.moves).cancel p.origin (neg uv pair) (neg xy xu) ▸ pair

/-- A radial image of an old edge forces reciprocal adjoint factors,
    without a prior transfer law on scalars. -/
theorem signed_edge_product (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (xy : Q x y) (uv : Q u v) (sx : ProjectiveScale Q e i x u)
    (sy : ProjectiveScale Q e j y v) (jk : Adjoint Q e f j k) :
    Times Q e f i k e := by
  obtain ⟨_,_,yx,_⟩ := pair_value p y x
  have base := signed_link_value p anc (p.symmetric xy) xy yx
  have nn : ¬ Origin Q _ := fun z => z e (p.symmetric ((pair_hit p base).mp xy))
  obtain ⟨_,jn⟩ := p.product jk.radial base.1
  obtain ⟨_,kn⟩ := p.product jk.1 base.1
  have vx := scale_pairing_left p sy yx jn
  obtain ⟨_,_,xv,_⟩ := pair_value p x v
  obtain rfl := adjoint_unique p (pair_hermitian p vx xv)
    (jk.product p (pair_hermitian p yx base) jn (ab kn))
  obtain ⟨_,iw⟩ := p.product sx.1 xv.1
  obtain rfl := pair_unique p (scale_pairing_left p sx xv iw) (signed_link_value p anc xy uv base)
  obtain ⟨_,ik⟩ := p.product sx.1 jk.1
  exact p.cancel_right nn (p.associate ik kn iw) (p.unit_left base.1) ▸ ik

/-- Only the three incident pairs and the three ray incidences
    are used. In particular there is no assumption on a pole. -/
theorem signed_triangle_diagonal (law : ReturnsAt K e f o)
    (xy : Links K x y) (xz : Links K x z) (yz : Links K y z)
    (uv : Links K u v) (uw : Links K u w) (vw : Links K v w)
    (xu : Aligned (Links K) x u) (yv : Aligned (Links K) y v)
    (zw : Aligned (Links K) z w) (old : K x x d) : K u u d := by
  obtain ⟨p,anc,ab,_⟩ := geometry law
  have nx : ¬ Origin (Links K) x := fun ox => ox y xy
  obtain ⟨i,sx⟩ := along_scale p nx xu
  obtain ⟨j,sy⟩ := along_scale p (fun oy => oy z yz) yv
  obtain ⟨k,sz⟩ := along_scale p (fun oz => oz x (p.symmetric xz)) zw
  obtain ⟨_,kl⟩ := adjoint_exists p sz.1
  have il := signed_edge_product p anc ab xz uw sx sz kl
  have jl := signed_edge_product p anc ab yz vw sy sz kl
  have nl := (live_factors p ((p.incidence.projective_times p.moves _ _ _).mpr il) p.unit).2
  obtain rfl := p.cancel_right nl il jl
  obtain ⟨_,ij⟩ := adjoint_exists p sx.1
  exact (signed_scale_diagonal law nx sx ij old).mpr (signed_edge_product p anc ab xy uv sx sy ij)

#print axioms signed_old_triangle
#print axioms signed_link_value
#print axioms signed_edge_product
#print axioms signed_triangle_diagonal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SignedFrame
