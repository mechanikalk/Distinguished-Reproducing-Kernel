import LocalRotationMove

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


/-- Slide a neighbor of f by the motion that takes o to e. Both
    neighbors cannot read as o on the first line, since together
    they would force e and o to have identical rows. -/
theorem lr_second (ho : Origin (Links K) o) (cov : AxisCover K e o)
    (g : OrbitEquation K e f o) (et : Links K e t) (pt : Partner K e t)
    (test : lg_near K e) (yf : Links K y f) : lr_reaches K e f := by
  have path : PathEquation K e f o (JointStop K e f o) := g
  have addr := contact_addresses path et
  have pop : Populated K :=
    et.elim (fun ⟨_,_,k,_⟩ => ⟨_,_,_,k⟩) (fun ⟨_,_,k,_⟩ => ⟨_,_,_,k⟩)
  obtain ⟨_,m,oe⟩ := (g.productive.mp pop).slides
  obtain ⟨z,yz⟩ := m.total y
  have zf := (m.along yz f (.inl rfl)).mp yf
  rcases lr_address ho cov et pt test (addr y) with r|yo
  · exact lr_onward ho cov test r (links_swap yf)
  rcases lr_address ho cov et pt test (addr z) with r|zo
  · exact lr_onward ho cov test r (links_swap zf)
  have ez := (m.compare (fun q => q t et) oe yz).mp (fun u ru => (yo u ru).symm)
  have hi : Same (Links K) e e o := fun u ru => (ez u ru).trans (zo u ru)
  have row := g.joint hi (fun u ru => (m.along oe u ru).symm)
  exact (ho t ((row t).mp et)).elim

/-- A single coupled relation carrying f to the first orbit suffices.
    If the point and its image both read as zero on the first line,
    then the point reads as zero on both lines. -/
theorem lr_global (ho : Origin (Links K) o) (cov : AxisCover K e o)
    (g : OrbitEquation K e f o) (et : Links K e t) (pt : Partner K e t)
    (test : lg_near K e) (c : Coupled K D) (fu : D f u)
    (pu : Partner K e u) : RawOrient K e := by
  have path : PathEquation K e f o (JointStop K e f o) := g
  have addr := contact_addresses path et
  obtain ⟨M,N,m,eu⟩ := pu
  intro x
  rcases lr_address ho cov et pt test (addr x) with r|xo
  · exact r
  obtain ⟨v,xv⟩ := c.1 x
  rcases lr_address ho cov et pt test (addr v) with r|vo
  · exact lr_chain c xv r
  have fo : Same (Links K) f x o := by
    intro i ri
    obtain ⟨w,iw⟩ := c.1 i
    have aw := total_on_axis m eu (four_aligned c.bridge fu iw ⟨_,ri,fun _ => Iff.rfl⟩)
    refine ⟨fun xi => ?_,fun oi => (ho i oi).elim⟩
    exact (ho w ((total_on_line vo aw).mp ((c.bridge.edge xv iw).mp xi))).elim
  have row := g.joint xo fo
  have idc : Coupled K Eq := by
    refine ⟨fun _ => ⟨_,rfl⟩,fun _ => ⟨_,rfl⟩,?_⟩
    rintro _ _ _ _ rfl rfl _ _ _
    exact Iff.rfl
  exact ⟨x,Eq,idc,rfl,o,zero_axis ho,fun i => (row i).symm⟩

theorem lr_from_hit (ho : Origin (Links K) o) (cov : AxisCover K e o)
    (g : OrbitEquation K e f o) (et : Links K e t) (pt : Partner K e t)
    (test : lg_near K e) (yf : Links K y f) : RawOrient K e := by
  obtain ⟨_,_,c,fu,pu⟩ :=
    lr_push ho cov (lr_second ho cov g et pt test yf) (links_swap yf)
  exact lr_global ho cov g et pt test c fu pu

theorem lr_orient (ho : Origin (Links K) o) (cov : AxisCover K e o)
    (loc : LocalEdges K e f) (g : OrbitEquation K e f o) (et : Links K e t)
    (pt : Partner K e t) (test : lg_near K e) : RawOrient K e := by
  obtain ⟨y,_,ty,_⟩ := loc t e (links_swap et)
  exact lr_from_hit ho cov g et pt test ((mark_test ty).1.mp (links_swap et))

theorem lr_iff (g : OrbitEquation K e f o) (cov : AxisCover K e o)
    (loc : LocalEdges K e f) (et : Links K e t) (pt : Partner K e t) (nc : Varies K) :
    RawOrient K e ↔ lg_near K e :=
  ⟨fun rot x _ => rot x,fun test => lr_orient (lg_silent g cov et pt nc test)
    cov loc g et pt test⟩

#print axioms lr_second
#print axioms lr_global
#print axioms lr_from_hit
#print axioms lr_orient
#print axioms lr_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
