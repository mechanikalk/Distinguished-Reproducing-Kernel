import ReturnOrbitCriteria


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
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
variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
/-- Even with the full product recurrence, matching at every radial
target and growth from the origin, the proposed mark can fail the
one orbit test. It then has a stationary point away from the origin. -/
theorem oc_freeze (h : mt_process Q e o M) :
    (∀ D H, sc_pair Q D D → sc_pair Q H H →
    let J := fun x y => ∃ z, Chain D H z x ∧ Chain H D z y
    ∃ x y z t, J x y ∧ J y z ∧ Q x t ∧ Q z t) ∧
    ∃ a N, Radial Q e a ∧ a≠e ∧ (∀ x y, Q x y → Q y x) ∧ ex_shift Q a o N ∧
      (∀ x, Q x a → ∃ b D, Bridge Q Q D ∧ D x b ∧ Aligned Q a b) ∧
      (∃ u f D, Q a u ∧ sx_quiet Q a f ∧ Bridge Q Q D ∧ D f a ∧
        oc_matches Q a o u D ∧ ∀ v, Q a v → oc_matches Q a o v D) ∧
      (∀ n, ∃ z, gr_past Q N o (n+1) z ∧ ¬ gr_past Q N o n z) ∧
      (∃ x, Radial Q a x ∧ N x x ∧ ∀ n y, gr_path N x n y → SameRow Q x y) ∧
      ¬ (∃ G b, sc_pair Q G G ∧ G a b ∧ Q a b) := by
  have p := uc_equivalent.mpr h
  obtain ⟨a,N,ra,ne,sym,s,free,t,_,grow,still,_⟩ := mt_freeze h
  obtain ⟨f,D,q,d,fa,r⟩ := t.2
  obtain ⟨_,_,_,_,hit,_⟩ := co_ref r (mt_ne s free)
  have st := mt_stage sym s free t
  refine ⟨(sq_return (cf_plain p.1)).mpr p.2,a,N,ra,ne,sym,s,fun x _ => t.1 x,
    ⟨_,f,D,hit,q,d,fa,oc_of_trials st d r q fa hit,fun _ => oc_of_trials st d r q fa⟩,
    grow,still,?_⟩
  intro orbit
  have g := cf_seed_of sym s st.2.1 t
  have clean := mt_clean h.1 h.2.1 h.2.2.1 h.2.2.2.1
  have shift := (pc_translate g).mp (((pc_static g).mp orbit).resolve_left (clean a))
  obtain ⟨x,_,xx,_⟩ := still
  obtain ⟨p,_,move⟩ := cf_translate g (ex_live_e sym s)
  obtain ⟨z,xz⟩ := p.total x
  exact move x z xz (shift x x z xx xz)

#print axioms oc_freeze
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
