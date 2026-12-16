import ReturnTransAddition
import ReturnTransRecovery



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


/-- A common displacement at any one point fixes the unit.
    Neither scalar commutativity nor a choice of labels is needed. -/
theorem tr_local_unit (g : tr_plane Q e o M) (h : tr_plane Q a b N)
    (xy : M x y) (xz : N x z) : SameRow Q y z ↔ e=a := by
  obtain ⟨f,p,_⟩ := tr_spine g
  have laws := sum_laws p
  have s := (tr_early_add g x y).mpr ⟨_,xy,fun _ => Iff.rfl⟩
  have t := (tr_early_add h x z).mpr ⟨_,xz,fun _ => Iff.rfl⟩
  constructor
  · intro row
    obtain ⟨u,xu⟩ := laws.reversible.total x e
    obtain ⟨v,xv⟩ := laws.reversible.total x a
    have eq := laws.cancel xv xu (fun k =>
      (laws.comm xv t k).trans ((row k).symm.trans (laws.comm xu s k).symm))
    exact (p.axis (show Radial Q e e from .inl rfl) eq).symm
  rintro rfl
  exact laws.single s t

/-- The same observation determines both tables cell for cell, even when
    the units, auxiliary directions and origins were chosen independently. -/
theorem tr_compare (g : tr_chart Q e o M) (h : tr_chart Q a b N)
    (xy : M x y) (xz : N x z) :
    (SameRow Q y z ↔ Agree (Dual Q e true) (Dual Q a true)) ∧
    (SameRow Q y z ↔ Agree (Dual Q e false) (Dual Q a false)) := by
  have eq := tr_local_unit (tr_weaken g) (tr_weaken h) xy xz
  obtain ⟨f,s⟩ := tr_start g
  obtain ⟨j,t⟩ := tr_start h
  have pos := ((sx_table s).unit (sx_table t)).symm
  refine ⟨eq.trans pos,eq.trans ⟨?_,?_⟩⟩
  · rintro rfl
    exact fun _ _ _ => Iff.rfl
  intro neg
  obtain ⟨r,v,_⟩ := sx_dual s
  obtain ⟨w,u,_⟩ := sx_dual t
  have rev : Agree (sh_table (Dual Q e true)) (sh_table (Dual Q a true)) := by
    intro i j k
    exact (sh_exact r i j k).trans ((v.dual e false i j k).symm.trans
      ((neg i j k).trans ((u.dual a false i j k).trans (sh_exact w i j k).symm)))
  apply pos.mpr
  exact fun i j k => ((sh_involution r).1 i j k).symm.trans
    ((sh_congr rev i j k).trans ((sh_involution w).1 i j k))

/-- Given two replies from possibly different marked seeds, agreement
    of one displacement is exactly agreement of both signs. -/
theorem tr_replies {L : X → X → X → Prop}
    (g : tr_chart Q e o M) (h : tr_chart Q a b N)
    (r : FullReply (kp_seed Q e o) K) (s : FullReply (kp_seed Q a b) L)
    (xy : M x y) (xz : N x z) :
    SameRow Q y z ↔ Agree K L ∧ Agree (sh_table K) (sh_table L) := by
  obtain ⟨c,_⟩ := tr_compare g h xy xz
  have u := kp_every (tr_chart_iff.mp ⟨M,g⟩) r
  have v := kp_every (tr_chart_iff.mp ⟨N,h⟩) s
  constructor
  · intro row
    have same : Agree K L := fun i j k =>
      (u i j k).trans (((c.mp row) i j k).trans (v i j k).symm)
    exact ⟨same,sh_congr same⟩
  rintro ⟨same,_⟩
  exact c.mpr fun i j k => (u i j k).symm.trans ((same i j k).trans (v i j k))

/-- A calibrated sparse reading or two successive incidence returns
    supply all crossed tests and a displacement. No plane is an input. -/
theorem tr_return :
    ((∃ L u, FullReply (kp_seed Q e o) L ∧ Equivalent Q (Links L) ∧
      ∀ z, ReadS L o o z ↔ z=u) ↔ ∃ M, tr_chart Q e o M) ∧
    ((∃ L A, FullReply (kp_seed Q e o) L ∧ FullReply L A ∧
      Equivalent Q (Links L) ∧ Equivalent Q (Links A)) ↔ ∃ M, tr_chart Q e o M) :=
  ⟨kp_one_meter.symm.trans tr_chart_iff.symm,kp_repeat.symm.trans tr_chart_iff.symm⟩

#print axioms tr_local_unit
#print axioms tr_compare
#print axioms tr_replies
#print axioms tr_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
