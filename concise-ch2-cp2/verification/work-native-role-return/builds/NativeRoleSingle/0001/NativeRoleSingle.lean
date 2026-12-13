import NativeRoleSurvey
import NativeRoleSite

/-! Relative reconstruction from a single recognized incidence, with the converse and the ordinary regeneration criterion. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l d m n : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}


variable {M N D : X → X → Prop} {h : X} {B W : X → Prop} {A : X → X → X → X → Prop}
variable {G F H : (X → X → Prop) → Prop}

theorem observed_of_datum (d : Datum K e f o) (eq : Equivalent Q (KernelEdges K)) :
    Observed Q K e f o := by
  have s := datum_input d
  have t := move_tests s.near.tests (P:=Q) (fun x y => (eq x y).symm)
  have v := (renew_unique t d eq).2
  have u := survey_change (renew_output t).1 (L:=K) (fun x y z => (v x y z).symm)
  exact ⟨incidence_of_tests t,fun x y => (eq x y).mpr,⟨o,e,e,s.near.unit_row e⟩,fun x y z =>
    (v x y z).trans (u.observe x y z).symm⟩

theorem observed_recognized_iff :
    Observed Q K e f o ∧ Recognized K Q ↔ Datum K e f o ∧ Equivalent Q (KernelEdges K) :=
  ⟨fun ⟨g,r⟩ => ⟨g.datum r,g.edges⟩,fun ⟨d,eq⟩ =>
    ⟨observed_of_datum d eq,(observed_of_datum d eq).global_recognized (datum_action d)⟩⟩

theorem observed_role_iff :
    Observed Q K e f o ∧ IndependentAction K ↔ Datum K e f o ∧ Equivalent Q (KernelEdges K) :=
  ⟨fun ⟨g,h⟩ => observed_recognized_iff.mp ⟨g,g.independent_recognized h⟩,
    fun ⟨d,eq⟩ => ⟨observed_of_datum d eq,datum_independent d⟩⟩

theorem Observed.confirm (g : Observed Q K e f o) (hit : Recognized K Q)
    (tick : ShiftEntry Q e f o e e h) (p : PanelTrack Q e f o b h z t) :
    Confirm Q K e f o t ↔ TableReturnTo Q K e f o t :=
  (confirm_iff g.spine g.contact g.edges g.probes).trans
    ((common_at_clock g.spine g.contact (g.recognized_iff.mp hit) tick p).trans (g.table t).symm)

theorem expand_at (w : WeakSite Q e f o) (inc : ∀ x y, KernelEdges K x y → Q x y)
    (occ : Populated K) (v : Agree K (Evolve Q e f o B)) : Expansion Q K e f o B := by
  obtain ⟨x,y,z,k⟩ := id occ
  obtain ⟨_,_,_,⟨_,_,_,_,m,me,_⟩,_⟩ := (v x y z).mp k
  exact ⟨w.site m me (w.active occ inc),inc,occ,v⟩

theorem observe_ordinary_iff :
    Observed (KernelEdges K) K e f o ↔
      WeakSite (KernelEdges K) e f o ∧ Populated K ∧ Agree K (Regenerate K e f o) := by
  constructor
  · intro g
    exact ⟨g.1.weakSite,g.2.2.1,fun x y z =>
      (g.renew x y z).trans (regenerate_renew g.spine g.contact x y z).symm⟩
  rintro ⟨w,occ,v⟩
  have g := expand_at (B:=Exhaustion _ e f o) w (fun _ _ h => h) occ v
  have r := observe_renew g.spine g.contact g.edges g.probes
  exact ⟨g.1,g.2.1,occ,fun x y z => (v x y z).trans
    ((regenerate_renew g.spine g.contact x y z).trans (r x y z).symm)⟩

theorem recognized_ordinary_iff :
    (WeakSite (KernelEdges K) e f o ∧ Populated K ∧ Agree K (Regenerate K e f o)) ∧
      Recognized K (KernelEdges K) ↔ Datum K e f o :=
  (and_congr observe_ordinary_iff.symm Iff.rfl).trans
    (observed_recognized_iff.trans ⟨And.left,fun d => ⟨d,fun _ _ => Iff.rfl⟩⟩)

theorem independent_ordinary_iff :
    (WeakSite (KernelEdges K) e f o ∧ Populated K ∧ Agree K (Regenerate K e f o)) ∧
      IndependentAction K ↔ Datum K e f o :=
  (and_congr observe_ordinary_iff.symm Iff.rfl).trans
    (observed_role_iff.trans ⟨And.left,fun d => ⟨d,fun _ _ => Iff.rfl⟩⟩)

#print axioms observed_of_datum
#print axioms observed_recognized_iff
#print axioms observed_role_iff
#print axioms Observed.confirm
#print axioms expand_at
#print axioms observe_ordinary_iff
#print axioms recognized_ordinary_iff
#print axioms independent_ordinary_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
