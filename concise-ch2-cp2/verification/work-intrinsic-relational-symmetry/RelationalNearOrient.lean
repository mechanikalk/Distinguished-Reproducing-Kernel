import RelationalNearAxis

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


variable {S T : X → Prop}

local notation "L" => Links K
variable {U V : X → X → Prop}


theorem rn_raw_hit (ho : Origin (Links K) o) (cov : AxisCover K e o)
    (g : Agree K (JointRead K e f o)) (part : ∀ x, ob_occurs K x)
    (det : rl_detect L e f) (s : Productive K e f o)
    (et : Links K e t) (pt : Partner K e t) (near : lg_near K e) :
    ∃ y, Links K f y := by
  obtain ⟨_,m,oe⟩ := s.slides
  obtain ⟨v,fv⟩ := m.total f
  have ev := (m.compare (fun h => h t et) oe fv).mp (cm_e_zero ho cov s)
  have vt := (total_on_line ev pt.aligned).mp et
  obtain ⟨u,D,c,vu,pu⟩ := lr_push ho cov (lr_partner near pt vt) vt
  obtain ⟨w,fw⟩ := c.1 f
  rcases lr_touch ho cov et pt (rl_address g (part w)) with ⟨a,_,wa⟩|zero
  · obtain ⟨b,ba⟩ := c.2.1 a
    exact ⟨b,(c.bridge.edge fw ba).mpr wa⟩
  exfalso
  apply cm_f_live ho s et
  intro y fy
  obtain ⟨z,_,d,fz,pz⟩ := lr_push ho cov
    (rn_raw_second ho cov g part et pt near (links_swap fy)) fy
  obtain ⟨l,yl⟩ := c.1 y
  have pw := (rn_raw_split ho cov g part det s et pt d fz pz ((c.bridge.edge fw yl).mp fy)).resolve_left
    (by
      rintro ⟨a,pa,wa⟩
      exact ho a ((total_on_line zero pa.aligned).mp wa))
  obtain ⟨b,ab,fb⟩ := cm_probe d fz et pt pz
  obtain ⟨j,bj⟩ := c.1 b
  obtain ⟨_,_,n,nfw⟩ := pw
  have aj := total_on_axis n nfw (four_aligned c.bridge fw bj ab)
  have vj := (total_on_line (m.along fv) ab).mp fb
  exact lr_cross_all ho s aj pu (links_swap ((c.bridge.edge vu bj).mp vj))


/-- One positive incidence extends the local rule to every point
    with the direct read. No prior table substitution law is used. -/
theorem rn_raw_orient (g : Agree K (JointRead K e f o)) (part : ∀ x, ob_occurs K x)
    (det : rl_detect L e f) (ho : Origin L o) (cov : AxisCover K e o)
    (near : lg_near K e) (ex : Links K e x) : RawOrient K e := by
  obtain ⟨_,pt,et⟩ := rn_raw_probe g part ho cov ex
  obtain ⟨_,fy⟩ := rn_raw_hit ho cov g part det (rl_productive g part) et pt near
  obtain ⟨_,_,c,fu,pu⟩ := lr_push ho cov
    (rn_raw_second ho cov g part et pt near (links_swap fy)) fy
  exact rn_raw_global ho cov g part det et pt near c fu pu

#print axioms rn_raw_hit
#print axioms rn_raw_orient
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
