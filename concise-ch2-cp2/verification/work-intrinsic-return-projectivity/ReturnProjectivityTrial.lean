import ReturnProjectivityReconstruct
import ReturnProjectivityEquiv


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

/-- Exact incidence reproduction with no bound on the number of
    possible output labels at any cell. -/
def pj_trial (Q : X → X → Prop) (e o : X) (K : X → X → X → Prop) :=
  (∃ x y, Q x y) ∧
  (∃ f, Trial (kp_seed Q e o) e f o ∧ K=fj_eval Q e f o) ∧
  Equivalent Q (Links K)

theorem pj_extend (h : pj_trial Q e o K) : kp_answer Q e o K := by
  obtain ⟨⟨x,y,xy⟩,⟨_,t,eq⟩,s⟩ := h
  obtain ⟨full,_,_,row⟩ := fj_seed_live t eq ((s x y).mp xy)
  exact kp_automatic full s row

theorem pj_recognize (h : kp_answer Q e o K) (three : pj_three Q) :
    dg_base Q e o := by
  obtain ⟨keep,v⟩ := kp_input h
  obtain ⟨a,f,c,w,g⟩ := kp_reply keep
  obtain ⟨rfl,rfl⟩ := kp_mark w
  have ab : Abelian (Links (kp_seed Q a c)) a f :=
    pj_commutative g.spine ((pj_three_change v).mp three)
  have d := g.tests_iff.mp (g.recognized_iff.mpr ab)
  exact dg_start.mpr ⟨f,dual_tests_start.mp (move_tests d v.reverse)⟩

/-- The projective condition replaces the previous finite observation
    on the exact same trial, with the same three names and no new output. -/
theorem pj_cell_iff : fj_cell Q e o K ↔ pj_trial Q e o K ∧ pj_three Q := by
  constructor
  · intro h
    obtain ⟨_,d,_⟩ := fj_answers h
    obtain ⟨_,st⟩ := dg_start.mp d
    exact ⟨⟨h.1,h.2.1,h.2.2.1⟩,pj_bound_three (pj_start.mpr ⟨_,st⟩).2⟩
  rintro ⟨h,three⟩
  have k := pj_extend h
  exact fj_cell_back k (kp_every_accepted (pj_recognize k three) k.1).2.1

theorem pj_motion (h : fj_cell Q e o K) :
    (pj_one Q ↔ dr_spectral K) ∧ (pj_one Q ↔ fj_datum Q) ∧
    (pj_one Q ↔ fj_twice Q e o) ∧ (pj_one Q ↔ cl_full K) := by
  obtain ⟨_,r,law,two⟩ := it_answer h
  have link := (pj_one_change (K:=K) h.2.2.1).trans (pj_kernel_one r)
  have full := link.trans (dr_iff r)
  exact ⟨link,full.trans law.symm,full.trans two.symm,full⟩

theorem pj_accept : po_keep Q e o K ↔ pj_trial Q e o K ∧ pj_three Q ∧ pj_one Q := by
  apply fj_star_iff.trans
  constructor
  · rintro ⟨cell,star⟩
    obtain ⟨t,h⟩ := pj_cell_iff.mp cell
    exact ⟨t,h,(pj_motion cell).2.1.mpr ((fj_gap cell).1.mpr star)⟩
  rintro ⟨t,h,u⟩
  have cell := pj_cell_iff.mpr ⟨t,h⟩
  exact ⟨cell,(fj_gap cell).1.mp ((pj_motion cell).2.1.mp u)⟩

#print axioms pj_trial
#print axioms pj_extend
#print axioms pj_recognize
#print axioms pj_cell_iff
#print axioms pj_motion
#print axioms pj_accept
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
