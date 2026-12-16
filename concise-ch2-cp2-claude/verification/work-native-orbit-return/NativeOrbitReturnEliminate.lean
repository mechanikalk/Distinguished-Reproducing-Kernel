import NativeOrbitReturnSeparation
import NativeOrbitReturnMotion
import NativeOrbitReturnBinary
import NativeOrbitReturnNeighbors
import NativeOrbitReturnCluster

/-! A contact at the proposed origin is impossible. The paired action may initially be entirely static. The proof does not assume a moving pair, a fixed point, an isolated row or decidable incidence. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times Corner Grid)
open PencilMoves (zero_axis)

variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i x y q s t u v a b r z w k n j l d : X}
variable {M N D T S : X → X → Prop}

variable {B : X → Prop}

theorem path_still_forbidden (g : PathEquation K e f o B) (s : HasPath K e f o B)
    (r : AxisCover K e o) (a : Orient K e) (sw : TableSwap K e f)
    (nc : Varies K) (u : Links K e x) (v : Links K o y) (m : ∀ x, RowStill K x) : False := by
  obtain ⟨_,_,tag⟩ : ∃ k z, ConstantRow K k z :=
    v.elim (fun ⟨_,_,_,h⟩ => ⟨_,_,h⟩) (fun ⟨_,_,_,h⟩ => ⟨_,_,h⟩)
  have no := orbit_no_common r a nc g.rows tag
  have ro : Radial (Links K) e o := .inr no
  obtain ⟨_,slide,me⟩ := s.slides
  have lo := slide.along me
  have ax := still_axis m r
  obtain ⟨cases,de⟩ := still_test m r (contact_addresses g v) no u
  have fail := still_absurd g m r a nc tag no lo u v de
  have shift := binary_shift ax ro no slide me de
  rcases cases with eo|ee
  · exact fail (shift (.inl eo))
  have oo : ¬ Links K o o := fun h => fail (shift (.inr ⟨ee,h⟩))
  exact fail (cluster_decision ax ro no a de ee oo (cluster_neighbors g ax ro no sw lo ee oo))

theorem PathEquation.isolated (g : PathEquation K e f o B) (s : HasPath K e f o B)
    (r : AxisCover K e o) (a : Orient K e) (sw : TableSwap K e f)
    (nc : Varies K) : Origin (Links K) o := by
  intro y v
  obtain ⟨_,slide,me⟩ := s.slides
  have ex : LabelOrbit K e f := by
    obtain ⟨_,d,ef,_⟩ := sw
    exact ⟨_,d,ef⟩
  have static : ¬ PairedMotion K :=
    fun m => orbit_motion_origin r a m ex (slide.along me) y v
  have empty : Origin (Links K) e := fun _ u => static (path_still_forbidden g s r a sw nc u v)
  obtain ⟨_,d,ef⟩ := ex
  have hf := ((Transport.links d).origin ef).mp empty
  exact empty y ((slide.along me y (.inr fun ⟨z,h,_⟩ => hf z h)).mp v)

theorem PathEquation.row (g : PathEquation K e f o B) (s : HasPath K e f o B)
    (r : AxisCover K e o) (a : Orient K e) (sw : TableSwap K e f)
    (nc : Varies K) : ConstantRow K o e :=
  s.constant_any (g.isolated s r a sw nc) a (fun x y z => (g.read x y z).mpr)

theorem StableSwap.table (sw : StableSwap K e f) : TableSwap K e f := by
  obtain ⟨_,m,ef,fe,_⟩ := sw
  exact ⟨_,m,ef,fe⟩

theorem still_forbidden (g : OrbitEquation K e f o) (s : Productive K e f o)
    (r : AxisCover K e o) (a : Orient K e) (sw : StableSwap K e f)
    (nc : Varies K) (u : Links K e x) (v : Links K o y) (m : ∀ x, RowStill K x) : False :=
  path_still_forbidden (B:=JointStop K e f o) g s r a sw.table nc u v m

theorem OrbitEquation.isolated (g : OrbitEquation K e f o) (s : Productive K e f o)
    (r : AxisCover K e o) (a : Orient K e) (sw : StableSwap K e f)
    (nc : Varies K) : Origin (Links K) o :=
  PathEquation.isolated (B:=JointStop K e f o) g s r a sw.table nc

theorem OrbitEquation.row (g : OrbitEquation K e f o) (s : Productive K e f o)
    (r : AxisCover K e o) (a : Orient K e) (sw : StableSwap K e f)
    (nc : Varies K) : ConstantRow K o e :=
  PathEquation.row (B:=JointStop K e f o) g s r a sw.table nc

theorem OrbitEquation.derive (g : OrbitEquation K e f o) (h : Populated K)
    (r : AxisOrbit K e o) (a : Orient K e) (sw : StableSwap K e f)
    (nc : Varies K) : ReturnsAt K e f o := by
  have s := g.productive.mp h
  exact ⟨⟨g.row s r.1 a sw nc,g.isolated s r.1 a sw nc,r,a,sw⟩,g⟩

theorem orbit_reduction : ReturnsAt K e f o ↔
    (∃ x y : X, x≠y) ∧ Populated K ∧ AxisOrbit K e o ∧ Orient K e ∧
    StableSwap K e f ∧ OrbitEquation K e f o := by
  constructor
  · intro k
    exact ⟨⟨o,e,fun eq => k.active (eq ▸ k.1.2.1)⟩,k.1.populated,k.1.2.2.1,
      k.1.2.2.2.1,k.1.2.2.2.2,k.2⟩
  rintro ⟨many,h,r,a,sw,g⟩
  exact g.derive h r a sw (g.varies (g.productive.mp h) many)

#print axioms path_still_forbidden
#print axioms PathEquation.isolated
#print axioms PathEquation.row
#print axioms StableSwap.table
#print axioms still_forbidden
#print axioms OrbitEquation.isolated
#print axioms OrbitEquation.row
#print axioms OrbitEquation.derive
#print axioms orbit_reduction
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
