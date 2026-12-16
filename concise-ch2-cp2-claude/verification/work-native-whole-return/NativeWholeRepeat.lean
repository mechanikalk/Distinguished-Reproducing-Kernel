import NativeWholeUniform

/-! Pointwise fixed points of the table update and their exact relation to the earlier geometric datum. -/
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

theorem common_at_clock (p : Spine Q e f o) (a : Anchor Q e) (c : Abelian Q e f)
    (tick : ShiftEntry Q e f o e e h) (r : PanelTrack Q e f o b h z t) :
    CommonReturn Q (ProbeSymmetry Q) e f o t ↔ Exhaustion Q e f o t := by
  constructor
  · intro k
    have path := r (fun _ w => PanelTrack Q e f o h h w w) .start
      (fun _ _ _ _ prev _ step => prev.step step step)
    exact (return_to_iff p a).mp (k _ _ tick path)
  intro k _ _ _ m
  exact (return_to_iff p a).mpr ((m.same_factors p c).symm ▸ k)

theorem recompute_renew (g : DualTests Q e f o) :
    Agree (Recompute Q (ProbeSymmetry Q) e f o) (Renew Q e f o) := by
  have p := g.1.geometry.spine
  have a := g.1.geometry.anchor
  have c : Abelian Q e f := (dilation_abelian p a).mp g.2
  have entry (x y z : X) := (shift_entry p x y z).trans (row_factor p a x y z).symm
  intro x y z
  constructor
  · rintro ⟨h,t,b,tick,stop,base,r⟩
    exact ⟨h,t,(entry _ _ _).mp tick,(common_at_clock p a c tick r).mp stop,b,
      (entry _ _ _).mp base,r⟩
  rintro ⟨h,t,k,stop,b,row,r⟩
  have tick := (entry _ _ _).mpr k
  exact ⟨h,t,b,tick,(common_at_clock p a c tick r).mpr stop,(entry _ _ _).mpr row,r⟩

theorem Repeated.reapply (g : Repeated K e f o) : Agree K (Reapply K e f o) :=
  fun x y z => (g.2.2 x y z).trans (recompute_renew g.tests x y z)

theorem Repeated.datum (g : Repeated K e f o) : Datum K e f o := by
  have d := survey_change (renew_output g.tests).1 (fun x y z => (g.reapply x y z).symm)
  exact reapply_iff.mpr ⟨d,g.reapply⟩

theorem repeated_iff : Repeated K e f o ↔ Datum K e f o := by
  refine ⟨Repeated.datum,fun d => ?_⟩
  have s := datum_input d
  exact ⟨datum_incidence d,⟨o,e,e,s.near.unit_row e⟩,fun x y z =>
    ((reapply_iff.mp d).2 x y z).trans (recompute_renew s.near.tests x y z).symm⟩

theorem repeated_once (g : SurveyInput Q K e f o) :
    let T := Update K e f o
    Equivalent Q (KernelEdges T) ∧ Repeated T e f o ∧ (Agree K T ↔ OrbitReturn Q K e f o) := by
  have v := recompute_renew (move_tests g.near.tests g.near.edges)
  have eq : Agree (Update K e f o) (Renew Q e f o) :=
    fun x y z => (v x y z).trans (reapply_renew g x y z)
  have r := survey_change (renew_output g.near.tests).1 (fun x y z => (eq x y z).symm)
  exact ⟨r.near.edges,repeated_iff.mpr (r.near.datum ((renew_fixed r).mp eq)),
    (Iff.intro (fun h x y z => (h x y z).trans (eq x y z))
      (fun h x y z => (h x y z).trans (eq x y z).symm)).trans (renew_fixed g)⟩

#print axioms common_at_clock
#print axioms recompute_renew
#print axioms Repeated.reapply
#print axioms Repeated.datum
#print axioms repeated_iff
#print axioms repeated_once
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
