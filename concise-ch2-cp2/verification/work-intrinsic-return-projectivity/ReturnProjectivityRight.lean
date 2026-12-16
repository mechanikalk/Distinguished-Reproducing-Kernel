import ReturnProjectivityBase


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

theorem pj_right_covers (p : Spine Q e f o) (ra : Radial Q e a) (na : ¬ Origin Q a) :
    Covers (RightScale Q e f a) := by
  constructor
  · intro x
    obtain ⟨_,_,g⟩ := p.cover x
    obtain ⟨_,ai⟩ := p.product g.1 ra
    obtain ⟨_,bi⟩ := p.product g.2.1 ra
    obtain ⟨_,k⟩ := p.incidence.make p.moves (product_axis ai) (product_axis bi)
    exact ⟨_,_,_,_,_,g,ai,bi,k⟩
  · intro y
    obtain ⟨_,_,k⟩ := p.cover y
    obtain ⟨_,r,ai,_⟩ := p.divide_right ra na k.1
    obtain ⟨_,s,bi,_⟩ := p.divide_right ra na k.2.1
    obtain ⟨_,g⟩ := p.incidence.make p.moves r s
    exact ⟨_,_,_,_,_,g,ai,bi,k⟩

/-- On the first leg multiply each coordinate on the right by a.
    On the other leg use the adjoint of its inverse. Adjoint reverses the
    order so that the inverse factors are adjacent in each pairing term. -/
theorem pj_right_pair (p : Spine Q e f o) (ra : Radial Q e a) (na : ¬ Origin Q a) :
    ∃ b, pj_pair Q (RightScale Q e f a) (RightScale Q e f b) := by
  obtain ⟨d,rd,nd,ad,_,_⟩ := p.two_sided_inverse ra na
  obtain ⟨b,db⟩ := adjoint_exists p rd
  have bd := db.reverse p
  refine ⟨b,pj_right_covers p ra na,pj_right_covers p db.1 (db.live p nd),?_⟩
  rintro x y u v ⟨_,_,_,_,gx,ia,ja,gu⟩ ⟨_,_,_,_,gy,mb,nb,gv⟩
  obtain ⟨_,ms⟩ := adjoint_exists p gy.1
  obtain ⟨_,ns⟩ := adjoint_exists p gy.2.1
  obtain ⟨_,dm⟩ := p.product rd ms.1
  obtain ⟨_,dn⟩ := p.product rd ns.1
  obtain ⟨_,im⟩ := p.product gx.1 ms.1
  obtain ⟨_,jn⟩ := p.product gx.2.1 ns.1
  obtain ⟨_,sum⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin
    (product_axis im) (product_axis jn)
  have left := pair_grid p gx gy ms ns im jn sum
  have right := pair_grid p gu gv (ms.product p bd mb dm) (ns.product p bd nb dn)
    (p.associate ia (p.inverse_undo ad dm) im) (p.associate ja (p.inverse_undo ad dn) jn) sum
  exact (probe_equal p left right).mpr rfl

#print axioms pj_right_covers
#print axioms pj_right_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
