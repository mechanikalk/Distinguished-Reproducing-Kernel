import GlueModels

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

/-- Regroup a recovered sum when the two intermediate sums are known. -/
theorem signed_regroup (p : Spine Q e f o) (xy : Plus Q e f x y a)
    (yz : Plus Q e f y z b) (az : Plus Q e f a z c) : Plus Q e f x b c := by
  have op := Seed.moves p.incidence p.moves
  obtain ⟨_,xb⟩ := op.sum_exists p.origin
    ((p.incidence.projective_plus p.moves _ _ _).mpr xy).1 yz.1
  exact (p.plus_assoc xy yz az xb).symm ▸ xb

/-- If the plus and minus forms have the same product with their
    respective adjoints, the two inputs add to zero. -/
theorem signed_trace_zero (p : Spine Q e f o)
    (av : Plus Q e f e v a) (bw : Plus Q e f e w b)
    (vc : Plus Q e f v c e) (wd : Plus Q e f w d e)
    (ab : Times Q e f a b m) (cd : Times Q e f c d m) : Plus Q e f v w o := by
  have op := Seed.moves p.incidence p.moves
  have plus := p.incidence.projective_plus p.moves
  have rv := ((plus _ _ _).mpr vc).1
  have rw' := ((plus _ _ _).mpr wd).1
  have rc := ((plus _ _ _).mpr vc).2.1
  obtain ⟨_,vw⟩ := p.product rv rw'
  obtain ⟨_,aw⟩ := p.product av.1 rw'
  obtain ⟨_,cw⟩ := p.product rc rw'
  obtain ⟨_,base⟩ := op.sum_exists p.origin (.inl rfl) (product_axis vw)
  obtain ⟨_,s⟩ := op.sum_exists p.origin rv rw'
  obtain ⟨_,t⟩ := op.sum_exists p.origin (product_axis vw) rv
  have comm {a b d : X} (s : Plus Q e f a b d) := op.commute p.origin s
  have up := p.plus_medial base s av
    (comm (p.right_dist av (p.unit_left rw') vw aw))
    (p.left_dist bw (p.unit_right av.1) aw ab)
  have cwP := p.left_dist wd cw cd (p.unit_right rc)
  have cwv := p.right_dist vc vw cw (p.unit_left rw')
  have cwt := signed_regroup p (comm cwv) t (comm s)
  have ct := signed_regroup p (comm vc) (comm t) base
  have down := p.plus_medial (op.plus_zero (product_axis cd) p.origin) cwt
    (comm cwP) (comm (op.plus_zero t.1 p.origin)) ct
  obtain ⟨_,ss⟩ := op.sum_exists p.origin s.1 s.1
  obtain rfl := op.cancel p.origin (signed_regroup p up ss down)
    (op.plus_zero base.1 p.origin)
  exact (p.pin (p.double_zero ⟨_,p.origin,ss⟩)) ▸ s

/-- Values of the two signed cubes are adjoint precisely along
    the skew directions. The comparison of their squared norms
    avoids choosing any cube root. -/
theorem signed_cubes_adjoint (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (vw : Adjoint Q e f v w) (av : Plus Q e f e v a) (vc : Plus Q e f v c e)
    (ax : Cube Q e a x) (cy : Cube Q e c y) : Adjoint Q e f x y ↔ Plus Q e f v w o := by
  have op := Seed.moves p.incidence p.moves
  have plus := p.incidence.projective_plus p.moves
  have rc := ((plus _ _ _).mpr vc).2.1
  have mul := p.incidence.projective_times p.moves
  constructor
  · intro xy
    obtain ⟨_,bw⟩ := op.sum_exists p.origin (.inl rfl) vw.1
    have aj := (adjoint_unit p).add p vw av bw
    obtain ⟨_,cj⟩ := adjoint_exists p rc
    obtain ⟨_,wd⟩ := op.sum_exists p.origin vw.1 cj.1
    obtain rfl := adjoint_unique p (vw.add p cj vc wd) (adjoint_unit p)
    obtain ⟨_,an⟩ := p.product aj.radial aj.1
    obtain ⟨_,cn⟩ := p.product cj.radial cj.1
    obtain ⟨_,zn⟩ := p.product xy.radial xy.1
    have one := Range.cube_magnitude p ab ax aj an xy zn
    have two := Range.cube_magnitude p ab cy cj cn (xy.reverse p) (ab zn)
    obtain rfl := fixed_cubic p anc ab (aj.product p (aj.reverse p) an an)
      (cj.product p (cj.reverse p) cn cn) one two
    exact signed_trace_zero p av bw vc wd an cn
  intro z
  have ec := cancel_offset p (op.commute p.origin z) vc
  have ac := (adjoint_unit p).add p vw av (op.commute p.origin ec)
  obtain ⟨_,a₂,ax'⟩ := ax
  obtain ⟨_,c₂,cy'⟩ := cy
  have aa := (mul _ _ _).mp a₂
  have cc := (mul _ _ _).mp c₂
  exact (ac.product p ac aa cc).product p ac ((mul _ _ _).mp ax') (ab ((mul _ _ _).mp cy'))

#print axioms signed_regroup
#print axioms signed_trace_zero
#print axioms signed_cubes_adjoint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SignedFrame
