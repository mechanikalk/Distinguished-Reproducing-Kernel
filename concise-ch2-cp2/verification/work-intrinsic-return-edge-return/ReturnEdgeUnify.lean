import ReturnEdgeContact
import ReturnEdgePropagate
import ReturnEdgeRebuild
import ReturnEdgeRecover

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


variable {A B : X → X → X → X → Prop} {r q : X}

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}
variable {V W Z P H J A₁ B₁ A₂ B₂ : X → Prop}
variable {α β γ δ ε ζ : (X → Prop) × (X → Prop)}

/-- One successful return of a single contact is sufficient.
    There is no persistence or bound on the other endpoints
    in this hypothesis. -/
theorem er_one_time (g : er_stage Q e o) {S : X → Prop}
    (r : sx_layer Q e S) (se : S e) (ek : Q e k)
    (pin : ∀ z, S z → Q z k → z=e) :
    ∀ z, sx_next Q (sx_quiet Q e) z → Aligned Q e z := by
  obtain ⟨_,step⟩ := g.2.2.1
  obtain ⟨f,nf,fe,incl⟩ := er_last r (ex_live_e g.1 step) se
  exact er_propagate g nf (er_one_line g ek nf fe (fun z q => pin z (incl z q)))

theorem er_reference (g : lm_base Q e o) (c : er_contact Q e e e) :
    er_guard Q e := by
  obtain ⟨_,_,_,_,_,_,_,u,_,_,_,_,walk,su,uk,pin,_⟩ := c
  obtain ⟨_,r,_⟩ := rb_trace walk
  have eq := pin u su uk
  exact (er_guard_iff g).mpr (er_one_time (er_stage_of g) (sc_layer r) (eq ▸ su) (eq ▸ uk) pin)

theorem er_default (g : lm_base Q e o) (p : er_answers Q e o) : er_guard Q e := by
  obtain ⟨_,step⟩ := g.2.2.1
  have ne : e≠o := fun eq => tr_live g.1 g.2.1 step (eq.symm ▸ g.2.1)
  exact er_reference g (((p e e (.inl rfl) (.inl rfl)).resolve_left ne).resolve_left ne)

/-- A successful query at an unknown time has a realization at
    two steps, which also preserves the answer on every repeat. -/
theorem er_normalize (g : lm_base Q e o) (h : er_guard Q e)
    (ra : Radial Q e a) (c : er_contact Q e a b) : er_match Q e a b := by
  obtain ⟨M,N,A,B,S,k,j,u,v,m,d,eb,walk,su,uk,pin,kj,vj⟩ := c
  obtain ⟨W,r,eu,bv⟩ := rb_trace walk
  obtain rfl := pin _ su uk
  have rank := er_direction g h
  have ea : Aligned Q e u := ⟨_,ra,fun _ => Iff.rfl⟩
  have ee : Aligned Q e e := ⟨_,.inl rfl,fun _ => Iff.rfl⟩
  obtain ⟨H,J,mh,_,sq⟩ := er_square g rank r su (fun z => z k uk) ea M N m
  exact ⟨_,_,H,J,A,B,k,j,u,v,er_two Q,mh,d,eb,
    ⟨Aligned Q e,ee,er_closed g rank,fun _ ez zk => er_project g ez ea zk uk⟩,
    (sq _ _).mp eu,er_end g rank ea,uk,(sq _ _).mp bv,kj,vj⟩

theorem er_upgrade (g : lm_base Q e o) (p : er_answers Q e o) : er_pairs Q e o :=
  fun a b ra rb => (p a b ra rb).imp id (fun h => h.imp id (er_normalize g (er_default g p) ra))

theorem er_law (g : lm_base Q e o) (p : er_answers Q e o) : lm_law Q e o :=
  er_recover g (er_default g p) (er_upgrade g p)

theorem er_answers_of (l : lm_law Q e o) : er_answers Q e o := by
  obtain ⟨old,c⟩ := lm_marked.mp l
  have loc := rb_local_of old c
  obtain ⟨M,step⟩ := l.1.2.2.1
  obtain ⟨w,_,we⟩ := tr_calibrate l.1.2.1 step
  intro a b ra rb
  rcases loc a b ra rb with eq|eq|⟨H,J,A,B,S,v,m,d,eb,av,walk,sa,ret⟩
  · exact .inl eq
  · exact .inr (.inl eq)
  obtain ⟨W,r,ea,_⟩ := rb_trace walk
  have pair := sc_pair_run r m
  obtain ⟨k,wk⟩ := pair.2.1.1 w
  obtain ⟨j,kj⟩ := d.2.1.1 k
  have ak := (pair.2.2 ea wk).mp (l.1.1 _ _ we)
  refine .inr (.inr ⟨H,J,A,B,S,k,j,a,v,m,d,eb,walk,sa,ak,?_,kj,(d.2.2 av kj).mp ak⟩)
  intro z sz zk
  exact ((ret z sz).resolve_right (fun n => n ⟨k,ak,zk⟩)).symm

#print axioms er_one_time
#print axioms er_reference
#print axioms er_default
#print axioms er_normalize
#print axioms er_upgrade
#print axioms er_law
#print axioms er_answers_of
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
