import ClosureMarkTransfer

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


theorem cm_f_live (ho : Origin (Links K) o) (s : Productive K e f o)
    (et : Links K e t) : ¬ Origin (Links K) f := by
  intro no
  obtain ⟨_,m,oe⟩ := s.slides
  exact ho t ((m.along oe t (.inr (fun ⟨z,h,_⟩ => no z h))).mpr et)

theorem cm_e_zero (ho : Origin (Links K) o) (cov : AxisCover K e o)
    (s : Productive K e f o) : Same (Links K) e o f := by
  intro a ra
  refine ⟨fun h => (ho a h).elim,?_⟩
  intro fa
  have pa := (cov a ⟨a,ra,fun _ => Iff.rfl⟩).resolve_left
    (fun eq => ho f (eq ▸ links_swap fa))
  exact (lr_cross_all ho s (show Aligned (Links K) f f from ⟨_,.inl rfl,fun _ => Iff.rfl⟩)
    pa fa).elim

theorem cm_probe (c : Coupled K D) (fu : D f u)
    (et : Links K e t) (pt : Partner K e t) (pu : Partner K e u) :
    ∃ b, Aligned (Links K) f b ∧ Links K f b := by
  obtain ⟨_,pa,ua⟩ := lg_move et pt pu
  obtain ⟨_,pb,fb⟩ := lr_pull c fu pu fu pa ua
  exact ⟨_,pb.aligned,fb⟩

/-- Slide f along the first direction and rotate the resulting
    point onto the marked line. Its companion cannot read as zero
    on that line, since the slide preserves transverse readings. -/
theorem cm_hit (ho : Origin (Links K) o) (cov : AxisCover K e o)
    (g : OrbitEquation K e f o) (s : Productive K e f o)
    (et : Links K e t) (pt : Partner K e t) (near : lg_near K e) :
    ∃ y, Links K f y := by
  obtain ⟨_,m,oe⟩ := s.slides
  obtain ⟨v,fv⟩ := m.total f
  have ev := (m.compare (fun h => h t et) oe fv).mp (cm_e_zero ho cov s)
  have vt := (total_on_line ev pt.aligned).mp et
  obtain ⟨u,D,c,vu,pu⟩ := lr_push ho cov (lr_partner near pt vt) vt
  obtain ⟨w,fw⟩ := c.1 f
  have path : PathEquation K e f o (JointStop K e f o) := g
  rcases lr_touch ho cov et pt (contact_addresses path et w) with ⟨a,_,wa⟩|zero
  · obtain ⟨b,ba⟩ := c.2.1 a
    exact ⟨b,(c.bridge.edge fw ba).mpr wa⟩
  exfalso
  apply cm_f_live ho s et
  intro y fy
  obtain ⟨z,_,d,fz,pz⟩ := lr_push ho cov
    (lr_second ho cov g et pt near (links_swap fy)) fy
  obtain ⟨l,yl⟩ := c.1 y
  have pw := (lr_split ho cov g s et pt d fz pz ((c.bridge.edge fw yl).mp fy)).resolve_left
    (by
      rintro ⟨a,pa,wa⟩
      exact ho a ((total_on_line zero pa.aligned).mp wa))
  obtain ⟨b,ab,fb⟩ := cm_probe d fz et pt pz
  obtain ⟨j,bj⟩ := c.1 b
  obtain ⟨_,_,n,nfw⟩ := pw
  have aj := total_on_axis n nfw (four_aligned c.bridge fw bj ab)
  have vj := (total_on_line (m.along fv) ab).mp fb
  exact lr_cross_all ho s aj pu (links_swap ((c.bridge.edge vu bj).mp vj))

#print axioms cm_f_live
#print axioms cm_e_zero
#print axioms cm_probe
#print axioms cm_hit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
