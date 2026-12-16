import DecisionSigned
import DecisionMetric

/- Separate pointwise rigidity, assembly of representatives, and equality
   of functions. The last two are explicit in the old bundled statement. -/
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l m j' p q t' : Y}
open PencilMoves (signed_axis gram_axis)

theorem endpoint_grid_exact (h : Three Q e f i) (k : Three R l m j')
    (tab : SameTable Q e f i R l m j') :
    EndpointGrid Q e f i R l m j' x p ↔ Profile.Matches Q e f i x R l m j' p := by
  refine ⟨fun g => g.matches h k tab,?_⟩
  obtain ⟨get,give,d⟩ := (same_table_iff_endpoint_incidence h k).mp tab
  intro eq
  obtain ⟨y,gy,row⟩ := ((d.compare h k get give).exact h k x p).mp eq
  obtain ⟨u,v,s,t,gx,grid,gu,gv⟩ := gy
  obtain ⟨_,a,b,c,_⟩ := k.ground
  obtain ⟨_,_,gp⟩ := a.grid.cover p
  obtain ⟨rfl,rfl⟩ := (a.row_labels b c k.no_box grid gp).mp row
  exact ⟨u,v,s,t,gx,gp,gu,gv⟩

theorem endpoint_isomorphism_iff (u : InfiniteEquation (unionMeaning Q e f i))
    (v : InfiniteEquation (unionMeaning R l m j')) (sx : StableEquality X) (sy : StableEquality Y) :
    MarkedComparison Q e f i R l m j' ↔
      (Receives Q e f i R l m j' ∧ Receives R l m j' Q e f i ∧ EndpointIncidence Q e f i R l m j') ∧
      ∃ g : X → Y, (∀ x, EndpointGrid Q e f i R l m j' x (g x)) ∧
        ∀ w : X → Y, (∀ x, EndpointGrid Q e f i R l m j' x (w x)) → w=g := by
  have h := u.geometry
  have k := v.geometry
  have cond := same_table_iff_endpoint_incidence h k
  apply (Profile.function_iff h k sx sy).trans
  constructor
  · rintro ⟨tab,g,sel,one⟩
    exact ⟨cond.mp tab,g,fun x => (endpoint_grid_exact h k tab).mpr (sel x),
      fun w gw => one w fun x => (endpoint_grid_exact h k tab).mp (gw x)⟩
  rintro ⟨tests,g,sel,one⟩
  have tab := cond.mpr tests
  exact ⟨tab,g,fun x => (endpoint_grid_exact h k tab).mp (sel x),
    fun w gw => one w fun x => (endpoint_grid_exact h k tab).mpr (gw x)⟩

theorem endpoint_rigidity (h : Three Q e f i) (k : Three R l m j')
    (get : Receives Q e f i R l m j') (give : Receives R l m j' Q e f i)
    (agree : EndpointIncidence Q e f i R l m j') :
    let G := EndpointGrid Q e f i R l m j'
    Profile.Compares Q e f i R l m j' G ∧
    (∀ H, Profile.Compares Q e f i R l m j' H →
      ∀ x p q, G x p → H x q → SameRow R p q) ∧
    ∀ x y p q, G x p → G y q → ∀ sign z, Dual Q e sign x y z →
      ∃ t, EndpointAxis Q e f i R l m j' z t ∧ Dual R l sign p q t ∧
        ∀ v, Dual R l sign p q v → v=t := by
  have g := agree.compare h k get give
  refine ⟨g,fun _ a _ _ _ => g.agree a h k,?_⟩
  intro x y p q xp yq sign z val
  obtain ⟨_,ra,_,uniq⟩ := (panel_of_three h).dual_value sign x y
  have rz := (uniq z val).symm ▸ ra
  obtain ⟨t,_,az⟩ := EndpointIncidence.axis (EndpointIncidence.flip agree) k h give rz
  have out := (endpoint_signed h k get give agree xp yq az.flip sign).mp val
  exact ⟨t,az.flip,out,fun _ other => (panel_of_three k).dual_unique other out⟩

#print axioms endpoint_grid_exact
#print axioms endpoint_isomorphism_iff
#print axioms endpoint_rigidity
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
