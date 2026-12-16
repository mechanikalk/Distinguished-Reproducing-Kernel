import SymmetryTrackFrame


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

/-- The normalization uses one slide, including only the
    incidence of its preimage with its image at the silent point. -/
def sx_base (Q : X → X → Prop) (e f o : X) :=
  (∀ x y, Q x y → Q y x) ∧ Thin Q ∧ Origin Q o ∧
  (∃ M a, Slide Q f M ∧ M a o ∧ M o e ∧ Q a e) ∧
  (∀ x, ∃ a, Radial Q e a ∧ Same Q e x a) ∧
  (∀ x, ∃ y D, ProbeSymmetry Q D ∧ D x y ∧ Aligned Q e y) ∧
  Detects Q e f

theorem sx_of_start (st : Start Q e f o) : sx_base Q e f o ∧ rl_once Q e o := by
  obtain ⟨sym,thin,ho,⟨M,m,oe,all⟩,_,_,one⟩ := sn_start st
  obtain ⟨a,ao⟩ := m.onto o
  have p := (start_iff.mp st).realizes.spine
  refine ⟨⟨sym,thin,ho,⟨M,a,m,ao,oe,all _ ao⟩,?_,sn_align st,detects_spine p⟩,one⟩
  intro x
  obtain ⟨b,_,g⟩ := p.cover x
  exact ⟨b,g.1,flip g.2.2.1⟩

theorem sx_coordinates (b : sx_base Q e f o) (one : rl_once Q e o) :
    ∃ i, Spine Q e i o ∧ Anchor Q e ∧ Abelian Q e i ∧
      (∀ x y, Same Q f x y ↔ Same Q i x y) := by
  obtain ⟨sym,thin,zero,⟨M,a,m,ao,oe,ae⟩,cover,turn,det⟩ := b
  have ne : ¬ Origin Q e := fun z => z _ (sym _ _ ae)
  let A := sx_edges Q e o
  have s : Equivalent Q (Links A) := sx_graph sym zero ne
  have g : br_base A e f o := by
    refine ⟨?_,fun _ => sx_keep s,_,bn_move_slide s m,oe⟩
    intro x
    obtain ⟨u,r,h⟩ := cover x
    exact sx_address ((s.radial _ _).mp r) ((s.same _ _ _).mp h)
  have rot : RawOrient A e := by
    apply sx_orient
    intro x
    obtain ⟨y,D,d,xy,ay⟩ := turn x
    exact ⟨y,D,bn_move_symmetry s d,xy,(aligned_change s _ _).mp ay⟩
  have small : Thin (Links A) := by
    intro x y k
    exact thin (fun z => (s x z).trans ((k z).trans (s y z).symm))
  have sep : Detects (Links A) e f := by
    intro x k
    exact (s.origin x).mp (det x fun t r h =>
      k t (r.imp (s.radial e t).mp (s.radial f t).mp) ((s x t).mp h))
  have ax := sx_axis s zero ne one
  obtain ⟨i,fi,_,p⟩ := sx_frame g (sx_vertex zero) ((s.origin _).mp zero) small ax
    ((s _ _).mp (sym _ _ ae)) rot sep
  have q := spine_under s.reverse p
  have step := (br_slide fi).mp (bn_move_slide s m)
  have pre := q.predecessor (bn_move_slide s.reverse step) oe ao
  exact ⟨i,q,⟨o,a,zero,pre.1,pre.2,ae⟩,rl_once_commute q one,
    fun x y => (s.same _ _ _).trans ((cm_partner_same fi x y).symm.trans (s.same _ _ _).symm)⟩

theorem sx_start (b : sx_base Q e f o) (one : rl_once Q e o) :
    ∃ i, Start Q e i o ∧ ∀ x y, Same Q f x y ↔ Same Q i x y := by
  obtain ⟨i,p,anc,ab,same⟩ := sx_coordinates b one
  exact ⟨i,start_iff.mpr ((commute_presents p).mpr ⟨anc,(commute_abelian p).mpr ab⟩),same⟩

#print axioms sx_base
#print axioms sx_of_start
#print axioms sx_coordinates
#print axioms sx_start
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
