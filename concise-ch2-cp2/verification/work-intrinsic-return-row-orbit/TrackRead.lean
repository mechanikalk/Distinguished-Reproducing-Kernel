import TrackBalance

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

variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
variable {L : X → X → X → Prop}

variable {p q r s n g : X}

/-- At each successor the new compact reading a has shortfall r = d − a.
    The exact relation x r = a g pins this between one and two steps. -/
theorem trq_error (w : rw_marked Q e o f M D P)
    (read : Concise.ContactInput.readings Q e K L) (ee : IntrinsicSum Q e e d)
    (hx : trq_orbit Q e o d x) (xy : trq_move Q e o d x y)
    (xg : IntrinsicSum Q x g y) (h : trm_cell Q e o K L y a b) :
    ∃ r t, IntrinsicSum Q a r d ∧ am_mul Q e o d g t ∧
      ro_less Q e o g r ∧ ro_less Q e o r t ∧
      ∃ u, am_mul Q e o x r u ∧ am_mul Q e o a g u := by
  have pd := trq_two w ee
  have px := xy.1
  have py := xy.2.1
  have pg := trq_gap_pos w ee ⟨x,y,hx,xy,xg⟩
  have ya := ((trm_cell_iff w read py).mp h).1
  have pa := cq_pos w py ya
  have ad := trq_under w ee (trq_push hx xy) ya
  have l := (trq_grow w ee hx).2.2 _ xy
  have ey := trq_le_lt w (ro_unit w) px (trq_band w ee hx).2.1 l
  have xa := ro_trans w l ((cq_grow w py ya).1 ey)
  obtain ⟨r,pr,ar⟩ := ad
  have ad' : ro_less Q e o a d := ⟨r,pr,ar⟩
  have rx := cq_axis w px
  have ra := cq_axis w pa
  obtain ⟨z,xd,_⟩ := am_total w rx d
  have xx := (rc_mul_step w ee (am_one_right w rx)).mp xd
  have ay := ah_reverse w ra ((trq_balance w read ee px py xx h).1.mp xy)
  obtain ⟨i,xi,_⟩ := am_total w rx a
  obtain ⟨u,xr,_⟩ := am_total w rx r
  obtain ⟨v,ag,_⟩ := am_total w ra g
  have uv := (an_group w).cancel (ag_distrib w ar xi xr xd)
    (ag_distrib w xg (ah_reverse w ra xi) ag ay) am_refl
  have au := am_move w ag am_refl am_refl (am_rev uv)
  obtain ⟨j,xj,_⟩ := am_total w rx g
  obtain ⟨t,dg,_⟩ := am_total w (cq_axis w pd) g
  have rg := cq_axis w pg
  have gu := ah_reverse w rg au
  have gr := (ro_dilate w px xj xr).mpr
    ((ro_dilate w pg (ah_reverse w rg xj) gu).mp xa)
  have ut := (ro_dilate w pg gu (ah_reverse w rg dg)).mp ad'
  have ur : ¬ ro_less Q e o u r := fun z =>
    (trq_band w ee hx).2.1 ((ro_dilate w pr (ah_reverse w (cq_axis w pr) xr)
      (am_one_right w (cq_axis w pr))).mpr z)
  exact ⟨r,t,ar,dg,gr,trq_le_lt w pr (ro_times w px pr xr) ur ut,u,xr,au⟩

/-- Every real threshold below d is exceeded by an actual observation
    on a successor, accompanied by its reciprocal in the opposite table. -/
def trq_close (Q : X → X → Prop) (e o d : X) (K L : X → X → X → Prop) :=
  ∀ z, am_star Q e o z z → ro_less Q e o z d →
    ∃ x y a b, trq_orbit Q e o d x ∧ trq_move Q e o d x y ∧
      trm_cell Q e o K L y a b ∧ ro_less Q e o z a ∧ ro_less Q e o a d ∧
      am_mul Q e o a b e

theorem trq_close_iff (w : rw_marked Q e o f M D P)
    (read : Concise.ContactInput.readings Q e K L) (ee : IntrinsicSum Q e e d) :
    trq_close Q e o d K L ↔ trq_fine Q e o d := by
  constructor
  · intro close q pq
    obtain ⟨z,qz⟩ := (an_group w).reversible.onto q d
    have sz := ro_difference w (ro_self w pq.1) (ro_self w (trq_two w ee).1) qz
    obtain ⟨x,y,a,b,hx,xy,h,za,_⟩ := close z sz ⟨q,pq,an_swap w qz⟩
    obtain ⟨g,_,xg⟩ := (trq_grow w ee hx).2.2 _ xy
    obtain ⟨r,_,ar,_,gr,_⟩ := trq_error w read ee hx xy xg h
    obtain ⟨v,aq⟩ := (an_group w).reversible.total a q
    have dv := (ro_translate w qz (an_swap w aq)).mp za
    exact ⟨g,⟨x,y,hx,xy,xg⟩,ro_trans w gr ((ro_translate w ar aq).mpr dv)⟩
  rintro fine z _ ⟨q,pq,zq⟩
  have pd := trq_two w ee
  obtain ⟨u,pu,du⟩ := trq_ratio w pd pq
  obtain ⟨g,⟨x,y,hx,xy,xg⟩,gu⟩ := fine u pu
  obtain ⟨a,b,h⟩ := trm_cell_total w read xy.2.1
  obtain ⟨r,t,ar,dg,_,rt,_⟩ := trq_error w read ee hx xy xg h
  have rq := ro_trans w rt ((ro_dilate w pd dg du).mp gu)
  obtain ⟨v,aq⟩ := (an_group w).reversible.total a q
  have dv := (ro_translate w ar aq).mp rq
  have za := (ro_translate w (an_swap w zq) (an_swap w aq)).mpr dv
  obtain ⟨ya,ab⟩ := (trm_cell_iff w read xy.2.1).mp h
  exact ⟨x,y,a,b,hx,xy,h,za,trq_under w ee (trq_push hx xy) ya,ab⟩

theorem trq_close_marks (w : rw_marked Q e o f M D P)
    (read : Concise.ContactInput.readings Q e K L) (ee : IntrinsicSum Q e e d) :
    trq_close Q e o d K L ↔ tr_marks Q e o :=
  (trq_close_iff w read ee).trans (trq_fine_iff w ee)

#print axioms trq_error
#print axioms trq_close
#print axioms trq_close_iff
#print axioms trq_close_marks
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
