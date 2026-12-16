import RayPerp
import RayCriteria

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RayCycle
open Seed Direction Generation Continuity AreaLaw
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Radial Plus Times Grid Origin)
open MotionTest Fibres ContactsTest Readings Probes

variable {X : Type} {K : X → X → X → Prop} {e f o : X}


open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open PencilMoves (product_axis zero_axis)
variable {Q : X → X → Prop} {a b c d i j k t u v w x y z : X}
variable {D M N : X → X → Prop}

open NativeIncidencePlane (Same)
open Release
variable {r₁ r₂ q s : X}


theorem reversed (r : ReturnsAt K e f o) (h : OrthogonalOutputs K i j) :
    OrthogonalOutputs K j i :=
  ⟨by obtain ⟨x,y,xy,yx⟩ := h.1; exact ⟨y,x,yx,xy⟩,r.spine.symmetric h.2⟩

theorem live_axis (p : Spine Q e f o) (gu : Grid Q e f e j u) : ¬ Origin Q u := by
  intro z
  obtain rfl := p.pin z
  have eq := (p.incidence.coords p.moves gu (p.row_zero (zero_axis p.origin))
    (fun _ => Iff.rfl)).1
  exact p.unit (eq.symm ▸ p.origin)

/-- Orthogonal projection and residual from one nonzero vector.
    Two solutions have the same coefficient. -/
theorem project_split (p : Spine Q e f o) (nu : ¬ Origin Q u) (x : X) :
    ∃ a y z, ProjectiveScale Q e a u y ∧ IntrinsicSum Q y z x ∧
      Projective.pairing Q e z u o ∧
      ∀ b w t, ProjectiveScale Q e b u w → IntrinsicSum Q w t x →
        Projective.pairing Q e t u o → b=a := by
  have op := Seed.moves p.incidence p.moves
  obtain ⟨n,_,uu,_⟩ := pair_value p u u
  obtain ⟨m,_,xu,_⟩ := pair_value p x u
  obtain ⟨a,ra,eq,unique⟩ := p.divide_right uu.1 ((diagonal_live p uu).mp nu) xu.1
  obtain ⟨y,sy⟩ := scale_full p ra u
  obtain ⟨z,s⟩ := gap_displace p x y
  obtain ⟨_,_,zu,_⟩ := pair_value p z u
  obtain ⟨_,add⟩ := op.sum_exists p.origin xu.1 zu.1
  obtain rfl := pair_unique p (add_first p s (scale_pairing_left p sy uu eq) zu add) xu
  obtain rfl := op.cancel p.origin add (op.plus_zero xu.1 p.origin)
  refine ⟨a,y,z,sy,s,zu,?_⟩
  intro b w t sw sum tu
  obtain ⟨_,mul⟩ := p.product sw.1 uu.1
  have pair := add_first p sum (scale_pairing_left p sw uu mul) tu
    (op.plus_zero (product_axis mul) p.origin)
  exact unique b (pair_unique p pair xu ▸ mul)

/-- Both components are recovered on the original carrier without
    choosing representatives of equal rows. -/
theorem ray_split (r : ReturnsAt K e f o) (h : OrthogonalOutputs K i j)
    (gu : Grid (Links K) e f e j u) (gv : Grid (Links K) e f e i v) (x : X) :
    let Q := Links K
    ∃ a b y z, ProjectiveScale Q e a u y ∧ ProjectiveScale Q e b v z ∧
      IntrinsicSum Q y z x ∧ Projective.pairing Q e y z o ∧
      ∀ c d w t, ProjectiveScale Q e c u w → ProjectiveScale Q e d v t →
        IntrinsicSum Q w t x → c=a ∧ d=b := by
  intro Q
  have p := r.spine
  obtain ⟨a,y,z,sy,sum,zu,only⟩ := project_split p (live_axis p gu) x
  obtain ⟨b,sz⟩ := (ray_polarity r h gu gv z).mp zu
  refine ⟨a,b,y,z,sy,sz,sum,ray_orthogonal r h gu gv sy sz,?_⟩
  intro c d w t sw st add
  have eq := only c w t sw add ((ray_polarity r h gu gv t).mpr ⟨d,st⟩)
  refine ⟨eq,?_⟩
  have op := Seed.moves p.incidence p.moves
  obtain ⟨_,_,vv,_⟩ := pair_value p v v
  obtain ⟨_,bn⟩ := p.product sz.1 vv.1
  obtain ⟨_,dn⟩ := p.product st.1 vv.1
  have hy := (ray_polarity r (reversed r h) gv gu y).mpr ⟨a,sy⟩
  have hw := (ray_polarity r (reversed r h) gv gu w).mpr ⟨c,sw⟩
  have l := add_first p sum hy (scale_pairing_left p sz vv bn)
    (op.commute p.origin (op.plus_zero (product_axis bn) p.origin))
  have k := add_first p add hw (scale_pairing_left p st vv dn)
    (op.commute p.origin (op.plus_zero (product_axis dn) p.origin))
  obtain rfl := pair_unique p k l
  exact p.cancel_right ((diagonal_live p vv).mp (live_axis p gv)) dn bn

#print axioms reversed
#print axioms live_axis
#print axioms project_split
#print axioms ray_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RayCycle
