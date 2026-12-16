import RelationalNearLift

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


theorem rn_raw_second (ho : Origin (Links K) o) (cov : AxisCover K e o)
    (g : Agree K (JointRead K e f o)) (part : ∀ x, ob_occurs K x)
    (et : Links K e t) (pt : Partner K e t)
    (test : lg_near K e) (yf : Links K y f) : lr_reaches K e f := by
  have addr := fun a => rl_address g (part a)
  obtain ⟨_,m,oe⟩ := (rl_productive g part).slides
  obtain ⟨z,yz⟩ := m.total y
  have zf := (m.along yz f (.inl rfl)).mp yf
  rcases lr_address ho cov et pt test (addr y) with r|yo
  · exact lr_onward ho cov test r (links_swap yf)
  rcases lr_address ho cov et pt test (addr z) with r|zo
  · exact lr_onward ho cov test r (links_swap zf)
  have ez := (m.compare (fun q => q t et) oe yz).mp (fun u ru => (yo u ru).symm)
  have hi : Same (Links K) e e o := fun u ru => (ez u ru).trans (zo u ru)
  exact (ho t ((total_on_line hi pt.aligned).mp et)).elim

theorem rn_raw_global (ho : Origin (Links K) o) (cov : AxisCover K e o)
    (g : Agree K (JointRead K e f o)) (part : ∀ x, ob_occurs K x)
    (det : rl_detect L e f) (et : Links K e t) (pt : Partner K e t)
    (test : lg_near K e) (c : Coupled K D) (fu : D f u)
    (pu : Partner K e u) : RawOrient K e := by
  have addr := fun a => rl_address g (part a)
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
  have row := det _ _ xo fo
  have idc : Coupled K Eq := by
    refine ⟨fun _ => ⟨_,rfl⟩,fun _ => ⟨_,rfl⟩,?_⟩
    rintro _ _ _ _ rfl rfl _ _ _
    exact Iff.rfl
  exact ⟨x,Eq,idc,rfl,o,zero_axis ho,fun i => (row i).symm⟩

theorem rn_raw_other (ho : Origin (Links K) o) (cov : AxisCover K e o)
    (g : Agree K (JointRead K e f o)) (part : ∀ x, ob_occurs K x)
    (det : rl_detect L e f) (s : Productive K e f o)
    (c : Coupled K D) (fu : D f u) (pu : Partner K e u)
    (quiet : ∀ a, Partner K e a → ¬ Links K x a) : Aligned (Links K) f x := by
  obtain ⟨v,xv⟩ := c.1 x
  obtain ⟨a,p⟩ := rl_address g (part v)
  obtain ⟨w,wa⟩ := c.2.1 a
  obtain ⟨M,N,m,eu⟩ := pu
  have au := total_on_axis (linked_reverse m) (show Reverse M u e from eu)
    (show Aligned (Links K) e a from ⟨_,p.1,fun _ => Iff.rfl⟩)
  have aw := four_aligned c.bridge.flip fu wa au
  have side : Same (Links K) e x w := by
    intro i ri
    rcases cov i ⟨_,ri,fun _ => Iff.rfl⟩ with eq|pi
    · subst i
      exact ⟨fun hit => (ho x (links_swap hit)).elim,fun hit => (ho w (links_swap hit)).elim⟩
    exact ⟨fun hit => (quiet i pi hit).elim,fun hit => (lr_cross_all ho s aw pi hit).elim⟩
  have other : Same (Links K) f x w := by
    intro i ri
    obtain ⟨j,ij⟩ := c.1 i
    have aj := total_on_axis m eu (four_aligned c.bridge fu ij ⟨_,ri,fun _ => Iff.rfl⟩)
    exact (c.bridge.edge xv ij).trans ((total_on_line (lr_read ho cov p) aj).trans
      (c.bridge.edge wa ij).symm)
  obtain ⟨b,rb,row⟩ := aw
  exact ⟨b,rb,fun i => (row i).trans (det _ _ side other i).symm⟩

theorem rn_raw_split (ho : Origin (Links K) o) (cov : AxisCover K e o)
    (g : Agree K (JointRead K e f o)) (part : ∀ x, ob_occurs K x)
    (det : rl_detect L e f) (s : Productive K e f o)
    (et : Links K e t) (pt : Partner K e t)
    (c : Coupled K D) (fu : D f u) (pu : Partner K e u) (xz : Links K x z) :
    (∃ a, Partner K e a ∧ Links K x a) ∨ Partner K f x := by
  rcases lr_touch ho cov et pt (rl_address g (part x)) with hit|zero
  · exact .inl hit
  have quiet (a : X) (pa : Partner K e a) : ¬ Links K x a :=
    fun xa => ho a ((total_on_line zero pa.aligned).mp xa)
  have ax := rn_raw_other ho cov g part det s c fu pu quiet
  obtain ⟨v,xv⟩ := c.1 x
  have av : Aligned (Links K) e v := by
    obtain ⟨_,_,m,eu⟩ := pu
    exact total_on_axis m eu (four_aligned c.bridge fu xv ax)
  have pv := (cov v av).resolve_left (by
    intro eq
    subst v
    exact (c.bridge.origin xv).mpr ho z xz)
  exact .inr (total_orbit_transfer (rl_motion g part c) fu xv pu pv)


#print axioms rn_raw_second
#print axioms rn_raw_global
#print axioms rn_raw_other
#print axioms rn_raw_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
