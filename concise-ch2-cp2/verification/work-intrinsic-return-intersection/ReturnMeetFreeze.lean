import ReturnMeetDatum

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

/-- The older two-target return condition supplies all the product
tests even for a displacement which may have a fixed point. -/
theorem mt_base_trials (h : gr_base Q e o M) :
    co_turns Q e o ∧ ∀ D, sc_pair Q D D → co_trials Q e o D := by
  have z := (gr_origin h).1
  have ne := ex_live_e h.1 h.2.1
  have neq : e≠o := fun eq => ne (eq.symm ▸ z)
  have loc := gr_local h
  have ans := er_base_answers h
  have stage : co_stage Q e o := ⟨h.1,z,⟨M,h.2.1⟩,h.2.2.2.1,loc.2⟩
  constructor
  · refine ⟨h.2.2.2.1,?_⟩
    obtain ⟨f,y,D,nf,ef,d,fy,ey,r⟩ := h.2.2.2.2
    have ye : Radial Q y e := by
      rcases co_radial loc.2 neq ey with eq|miss
      · exact .inl eq.symm
      exact .inr fun ⟨k,yk,ek⟩ => miss ⟨k,ek,yk⟩
    obtain ⟨t,te,_,ft⟩ := d.flip.ray fy ye
    have nt : ¬ Origin Q t := fun p => ne ((d.origin te).mp p)
    exact ⟨t,D,co_along stage nf nt ft ef,d,te,co_trials_of ans d r⟩
  intro D d
  obtain ⟨w,we⟩ := (ex_contact h.1 h.2.1 loc.1).1
  have both := ge_local h.1 ne neq h.2.2.1
  exact co_trials_of ans ⟨d.1.1,d.1.2.1,fun l r => d.2.2 l r⟩
    (ge_pair_cross (h.1 _ _ we) (ge_prior h.1 z ne both) d)

/-- Moving the unit changes the answer. All other tests, including
growth from the origin, can still hold on the same relation. -/
theorem mt_freeze (h : mt_process Q e o M) :
    ∃ a N, Radial Q e a ∧ a≠e ∧ (∀ x y, Q x y → Q y x) ∧ ex_shift Q a o N ∧
      ¬ N a a ∧ co_turns Q a o ∧ (∀ D, sc_pair Q D D → co_trials Q a o D) ∧
      (∀ n, ∃ z, gr_past Q N o (n+1) z ∧ ¬ gr_past Q N o n z) ∧
      (∃ x, Radial Q a x ∧ N x x ∧ ∀ n y, gr_path N x n y → SameRow Q x y) ∧
      ¬ ∃ i T, mt_process Q a i T := by
  obtain ⟨a,N,ra,ne,_,u,growth,_,still,bad⟩ :=
    uf_double_bad (co_motion.mp (mt_equivalent.mp h))
  obtain ⟨turns,all⟩ := mt_base_trials u
  refine ⟨a,N,ra,ne,u.1,u.2.1,?_,turns,all,growth,still,?_⟩
  · intro aa
    have oa := mt_restore u.1 u.2.1.1 u.2.1.2.1 aa (fun _ => Iff.rfl)
    exact ex_live_e u.1 u.2.1 (fun t at' => (gr_origin u).1 t ((oa t).mpr at'))
  rintro ⟨i,T,p⟩
  exact bad ⟨i,T,co_motion.mp (mt_equivalent.mp p)⟩

#print axioms mt_base_trials
#print axioms mt_freeze
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
