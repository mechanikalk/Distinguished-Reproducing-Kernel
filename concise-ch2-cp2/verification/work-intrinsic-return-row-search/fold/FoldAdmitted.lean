import FoldMatching
import SignedNameInput
import SignedPrior
import ReturnKeepExpand
import ReturnKeepFill
import NativeTotalSite
import NativeTotalReverse

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

open NativeIncidencePlane (Times)
open PencilMoves (zero_axis product_axis)
open Fibres ContactsTest Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open EdgeTest Positive ScriptSign ReversalAxis

/-- A trial supplies the missing separation of the original names on
    its axis. Both orders of the full table give the same result.
    No answer from the trial has yet been compared with the input. -/
theorem hs_admitted_axis (valid : hs_face K) (w : Trial K e f o) :
    DistinctAxis (Links K) e ∧ Concise.ContactInput.datum (Links K) ∧ ¬ Origin (Links K) e ∧
    (∀ i, hs_unit K i ↔ i=e) ∧ (∀ x, Origin (Links K) x ↔ x=o) := by
  have unit : hs_unit K e := ⟨o,w.1⟩
  have liveOf {U V : X → X → X → Prop} (s : rax_solution (Links K) e U V) :
      ¬ Origin (Links K) e := by
    obtain ⟨_,_,_,_,_,m,_,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
    exact pmx_live m.1 (ra_step m)
  have faces := hs_face_at valid unit
  have live : ¬ Origin (Links K) e :=
    faces.elim (fun h => liveOf h.2) (fun h => liveOf h.2)
  have axis : DistinctAxis (Links K) e := fun {_ _} rx yx =>
    w.2.2.1.regular live w.2.1 (rw_align rx) (fun t => (yx t).symm)
  refine ⟨axis,?_,live,?_,fun _ => ⟨w.2.2.1.pin live,fun eq => eq.symm ▸ w.2.1⟩⟩
  · rcases faces with ⟨_,s⟩|⟨_,s⟩
    · exact hs_exact_criterion.mpr ⟨e,_,_,s,axis⟩
    exact hs_exact_criterion.mpr ⟨e,_,_,s,axis⟩
  intro i
  refine ⟨fun u => ?_,fun eq => eq.symm ▸ unit⟩
  have row : SameRow (Links K) e i := faces.elim
    (fun h => (hs_common_unit h.2).1.mp u) (fun h => (hs_common_unit h.2).2.mp u)
  exact axis (.inl rfl) (fun t => (row t).symm)

/-- Producing one answer supplies thinness. On the compact side it
    forces every productive trial to give the full input back. -/
theorem hs_admitted_trial (valid : hs_face K) (w : Trial K e f o)
    (prod : Productive K e f o) :
    Thin (Links K) ∧ (¬ Links K e e → WholeComparison K ∧ hs_point_return K) := by
  obtain ⟨axis,_,live,_⟩ := hs_admitted_axis valid w
  have thin : Thin (Links K) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,stop,_⟩ := prod
    exact stop_thin (kp_rows w live) stop
  refine ⟨thin,fun off => ?_⟩
  rcases hs_face_at valid ⟨o,w.1⟩ with ⟨_,s⟩|⟨loop,_⟩
  · exact hs_name_point s thin axis
  exact (off loop).elim

/-- On an admitted input, preserving contacts in one full reply
    suffices for exact return. The compact procedure cannot preserve
    a self-contact at the unit of the reciprocal face. -/
theorem hs_admitted_transition (valid : hs_face K) (reply : FullReply K L) :
    Concise.ContactInput.datum (Links K) ∧
    (Equivalent (Links K) (Links L) ↔ WholeComparison K) ∧
    (WholeComparison K ↔ Agree K L) ∧
    (Agree K L → hs_face L ∧ WholeComparison L ∧
      ∀ x y z, hs_mate K x y z ↔ hs_mate L x y z) := by
  obtain ⟨e,f,o,w,prod,rfl⟩ := reply
  have input := (hs_admitted_axis valid w).2.1
  have all := (hs_admitted_trial valid w prod).2
  have again : FullReply K (SaturatedRead K e f (JointRead K e f o)) := ⟨e,f,o,w,prod,rfl⟩
  have eqAll : Equivalent (Links K) (Links (SaturatedRead K e f (JointRead K e f o))) →
      WholeComparison K := by
    intro eq
    suffices off : ¬ Links K e e from (all off).1
    intro loop
    obtain ⟨_,_,_,row⟩ := ((eq e e).mp loop).elim id id
    have g := kp_free_expand w eq row
    exact Polar.clean g.spine g.contact e loop
  refine ⟨input,⟨eqAll,fun whole => kp_link_eq (MatchesAll.same whole again)⟩,
    ⟨fun whole => MatchesAll.same whole again,fun ag => eqAll (kp_link_eq ag)⟩,?_⟩
  intro ag
  have whole := eqAll (kp_link_eq ag)
  have s := (hs_exact_admission (whole.returns w prod)).mp input
  have t := hs_replace_tables (V := hs_dual K) s (fun x y z => (ag x y z).symm)
    (fun _ _ _ => Iff.rfl)
  exact ⟨(hs_face_of t).1,whole.congr ag,
    fun x y z => ((hs_mates s).1 x y z).trans ((hs_mates t).1 x y z).symm⟩

/-- Admission and a single productive compact evaluation are equivalent
    to full return with the named datum. The starting side needs no
    supplied unit, test on the result, or separately chosen predecessor. -/
theorem hs_admitted_closure :
    ((∃ x y z, K x y z) ∧ (∀ x y z, hs_rebuild K x y z ↔ K x y z) ∧
      ∃ e f o, Trial K e f o ∧ Productive K e f o ∧ ¬ Links K e e) ↔
    WholeComparison K ∧ Concise.ContactInput.datum (Links K) := by
  constructor
  · rintro ⟨seed,fixed,e,f,o,w,p,off⟩
    have valid := hs_rebuild_fixed.mpr ⟨seed,fixed⟩
    exact ⟨((hs_admitted_trial valid w p).2 off).1,(hs_admitted_axis valid w).2.1⟩
  rintro ⟨whole,input⟩
  obtain ⟨e,f,o,w,p⟩ := whole.trial
  obtain ⟨valid,_,off,_⟩ := hs_from_compact.mp ((hs_exact_admission (whole.returns w p)).mp input)
  obtain ⟨seed,fixed⟩ := hs_rebuild_fixed.mp valid
  exact ⟨seed,fixed,e,f,o,w,p,off⟩

/-- The test is entirely between full tables. One productive output
    preserving links suffices, and all its entries are then forced. -/
theorem hs_admitted_reply :
    (hs_face K ∧ ∃ L, FullReply K L ∧ Equivalent (Links K) (Links L)) ↔
    WholeComparison K ∧ Concise.ContactInput.datum (Links K) := by
  constructor
  · rintro ⟨valid,L,reply,eq⟩
    obtain ⟨input,h,_⟩ := hs_admitted_transition valid reply
    exact ⟨h.mp eq,input⟩
  intro h
  obtain ⟨seed,fixed,e,f,o,w,p,_⟩ := hs_admitted_closure.mpr h
  exact ⟨hs_rebuild_fixed.mpr ⟨seed,fixed⟩,_,⟨e,f,o,w,p,rfl⟩,kp_link_eq (h.1.returns w p).2⟩

/-- A table with separated rows which fails the named datum cannot
    even occur as a populated output of the original reconstruction. -/
theorem hs_admitted_exclude (sep : ∀ x y, SameRow (Links K) x y → x=y)
    (bad : ¬ Concise.ContactInput.datum (Links K)) :
    ¬ hs_face K := by
  intro valid
  apply bad
  obtain ⟨i,s|s⟩ := hs_face_runs.mp valid
  · exact hs_exact_criterion.mpr ⟨i,_,_,s,fun {_ _} _ => sep _ _⟩
  exact hs_exact_criterion.mpr ⟨i,_,_,s,fun {_ _} _ => sep _ _⟩

#print axioms hs_admitted_axis
#print axioms hs_admitted_trial
#print axioms hs_admitted_transition
#print axioms hs_admitted_closure
#print axioms hs_admitted_reply
#print axioms hs_admitted_exclude
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
