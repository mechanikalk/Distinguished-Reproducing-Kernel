import ReturnCoAlgebra
import ReturnCoPlane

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

theorem co_start (g : co_process Q e o G) (d : Bridge Q R F)
    (de : F e E) (dz : F o O) (sep : ∀ a b, SameRow R a b → a=b)
    (p : Spine R E I O) (anc : Anchor R E) :
    Start R E I O ∧ rl_round R E O := by
  have ax := rs_orbit_map d de dz sep (co_initial g)
  have ab : Abelian R E I :=
    co_abelian p (fun rt u => co_unit p anc ax sep (co_transfer d (co_units g)) rt u)
  have st : Start R E I O := start_iff.mpr ((commute_presents p).mpr
    ⟨anc,(commute_abelian p).mpr ab⟩)
  refine ⟨st,?_⟩
  obtain ⟨r,s,_⟩ := sx_dual st
  apply (bn_move_round s _ _).mpr
  apply (rl_history r).mpr
  apply (script_sign_history_iff r).mpr
  apply (script_sign_squares_iff r).mpr
  intro x rx
  obtain ⟨a,t⟩ := co_roots g d de dz sep p ((s.radial _ _).mpr rx)
  exact ⟨a,(r.spine.incidence.projective_times r.spine.moves _ _ _).mp
    ((s.times _ _ _ _).mp ((p.incidence.projective_times p.moves _ _ _).mpr t))⟩

theorem co_return (g : co_process Q e o G) : ir_base Q e o ∧ sc_cycle Q e o := by
  obtain ⟨Y,R,F,E,I,O,d,sep,pin,de,dz,p,anc⟩ := co_plane g
  exact ir_iff.mpr ⟨pin,Y,R,F,E,I,O,d,sep,de,dz,co_start g d de dz sep p anc⟩

/-- The original joint experiment, with a second target and a second
reading at that same time, is a consequence of the unary tests. -/
theorem co_answers (g : co_process Q e o G) : er_answers Q e o :=
  er_answers_of (lm_marked.mpr (co_return g))

theorem co_forward (g : co_process Q e o G) : er_process Q e o G :=
  ⟨g.1,g.2.1,(lm_anchor_iff.mpr (lm_marked.mpr (co_return g)).1).2.2.1,co_answers g,g.2.2.1⟩

theorem co_trials_of (h : er_answers Q e o) (d : Bridge Q Q D)
    (cross : ge_cross Q e D D) : co_trials Q e o D := by
  intro a ra
  rcases h a a ra ra with eq|eq|⟨H,J,_,_,S,k,_,u,_,m,_,_,w,su,uk,pin,_⟩
  · exact .inl eq
  · exact .inl eq
  obtain rfl := pin u su uk
  exact .inr ⟨H,J,S,k,m,ge_walk_of w,su,uk,pin,
    co_expand d m (rs_weaken cross m)⟩

theorem co_backward (g : er_process Q e o G) : co_process Q e o G := by
  have h := er_same_motion.mp g
  obtain ⟨old,c⟩ := lm_marked.mp (lm_growth.mpr ⟨_,h⟩)
  have z := old.2.1
  refine ⟨g.1,g.2.1,g.2.2.2.2,fun _ => ⟨_,zero_axis z,zero_axis z⟩,?_,?_⟩
  · refine ⟨h.1.2.2.2.1,?_⟩
    obtain ⟨f,y,D,nf,ef,d,fy,ey,r⟩ := gr_one_of (gr_exact.mp h)
    have stage := er_stage_of (lm_growth.mpr ⟨_,h⟩).1
    have neq := (ex_projections (gr_exact.mp h)).2.2.2.1
    have ye : Radial Q y e := by
      rcases co_radial (er_axis_of g.2.2.2.1) neq ey with eq|miss
      · exact .inl eq.symm
      exact .inr fun ⟨k,yk,ek⟩ => miss ⟨k,ek,yk⟩
    obtain ⟨t,te,_,ft⟩ := d.flip.ray fy ye
    have nt : ¬ Origin Q t := fun p => ex_live_e g.1 g.2.1 ((d.origin te).mp p)
    exact ⟨t,D,er_along stage nf nt ft ef,d,te,co_trials_of g.2.2.2.1 d r⟩
  intro D d
  exact co_trials_of g.2.2.2.1 ⟨d.1.1,d.1.2.1,fun l r => d.2.2 l r⟩ (rs_cross old c d)

theorem co_equivalent : co_process Q e o G ↔ er_process Q e o G :=
  ⟨co_forward,co_backward⟩

theorem co_motion : co_process Q e o G ↔ gr_return Q e o G :=
  co_equivalent.trans er_same_motion

#print axioms co_start
#print axioms co_return
#print axioms co_answers
#print axioms co_forward
#print axioms co_trials_of
#print axioms co_backward
#print axioms co_equivalent
#print axioms co_motion
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
