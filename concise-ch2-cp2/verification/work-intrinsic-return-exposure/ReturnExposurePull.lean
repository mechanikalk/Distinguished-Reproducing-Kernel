import ReturnExposureBase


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

/-- Pull every observation back to the source, even for singular changes. -/
def ev_pull (Q M : X → X → Prop) :=
  (∀ x, ∃ u, M x u) ∧ ∀ k, ∃ j, ∀ {x u}, M x u → SameProbes Q x j u k

def ev_replace (Q : X → X → Prop) (e f i j x z : X) :=
  ∃ a b u v, Grid Q e f a b x ∧ ProjectiveScale Q e a i u ∧
    ProjectiveScale Q e b j v ∧ IntrinsicSum Q u v z

theorem ev_pull_change (p : Spine Q e f o) (i j : X) :
    ev_pull Q (ev_replace Q e f i j) := by
  constructor
  · intro x
    obtain ⟨_,_,gx⟩ := p.cover x
    obtain ⟨u,s⟩ := scale_full p gx.1 i
    obtain ⟨v,t⟩ := scale_full p gx.2.1 j
    obtain ⟨z,r⟩ := sum_full p u v
    exact ⟨z,_,_,_,_,gx,s,t,r⟩
  intro k
  obtain ⟨a,ra,ia,_⟩ := pair_value p i k
  obtain ⟨b,rb,jb,_⟩ := pair_value p j k
  obtain ⟨_,ac⟩ := adjoint_exists p ra
  obtain ⟨_,bd⟩ := adjoint_exists p rb
  obtain ⟨l,gl⟩ := p.incidence.make p.moves ac.1 bd.1
  refine ⟨l,?_⟩
  rintro x z ⟨_,_,_,_,gx,s,t,r⟩
  obtain ⟨_,ua⟩ := p.product gx.1 ra
  obtain ⟨_,vb⟩ := p.product gx.2.1 rb
  obtain ⟨_,sum⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin
    (product_axis ua) (product_axis vb)
  have g := pair_grid p gx gl (ac.reverse p) (bd.reverse p) ua vb sum
  have h := add_first p r (scale_pairing_left p s ia ua) (scale_pairing_left p t jb vb) sum
  exact (probe_equal p g h).mpr rfl

theorem ev_axis_map (p : Spine Q e f o) (s : ProjectiveScale Q e a i z) (j : X) :
    ev_replace Q e f i j a z := by
  obtain ⟨w,sw⟩ := scale_full p (zero_axis p.origin) j
  obtain rfl := pj_zero p p.origin sw
  exact ⟨_,_,_,_,p.row_zero s.1,s,sw,((sum_laws p).reversible.zero p.origin z).2⟩

theorem ev_mark_map (p : Spine Q e f o) (i j : X) :
    ev_replace Q e f i j f j := by
  obtain ⟨w,sw⟩ := scale_full p (zero_axis p.origin) i
  obtain rfl := pj_zero p p.origin sw
  obtain ⟨_,_,gj⟩ := p.cover j
  have h := (p.incidence.projective_scale p.moves e j j).mpr
    ⟨.inl rfl,_,_,_,_,gj,p.unit_left gj.1,p.unit_left gj.2.1,gj⟩
  exact ⟨_,_,_,_,p.incidence.mark p.origin,sw,h,((sum_laws p).reversible.zero p.origin j).1⟩

#print axioms ev_pull
#print axioms ev_replace
#print axioms ev_pull_change
#print axioms ev_axis_map
#print axioms ev_mark_map
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
