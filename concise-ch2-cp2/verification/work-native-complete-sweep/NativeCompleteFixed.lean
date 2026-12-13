import NativeCompleteEcho

/-! Exact reproduction and one witnessed entry suffice on the stated site. The empty table fails the equation even without the site hypotheses. -/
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

theorem echo_nonempty (g : Agree K (Echo K e f o)) : ¬ ¬ Populated K := by
  intro empty
  have zero (x : X) : Origin (KernelEdges K) x := fun y ⟨z,_,k,_⟩ => empty ⟨x,y,z,k⟩
  have slide : Slide (KernelEdges K) f (fun _ _ => True) := by
    refine ⟨⟨fun x => ⟨x,True.intro⟩,fun x => ⟨x,True.intro⟩,
      fun {k _ _ _ _} nk => (nk (zero k)).elim⟩,?_⟩
    exact fun {x y} _ z _ => ⟨fun k => (zero x z k).elim,fun k => (zero y z k).elim⟩
  have entry : ShiftEntry (KernelEdges K) e f o e e e :=
    ⟨e,_,.inl rfl,fun _ _ => Iff.rfl,slide,True.intro,True.intro⟩
  have endAt : Exhaustion (KernelEdges K) e f o e :=
    ⟨_,_,Walk.start,fun x _ => zero x⟩
  exact empty ⟨e,e,e,(g e e e).mpr ⟨e,⟨e,e,e,entry,endAt,entry,.start⟩,.inl rfl⟩⟩

theorem EchoFixed.renew (g : EchoFixed K e f o) : Agree K (Reapply K e f o) := by
  intro x y z
  exact (g.2.2 x y z).trans ((echo_restrict g.unit x y z).trans
    (regenerate_renew g.keeps.spine (g.keeps.contact g.sends).1 x y z))

theorem EchoFixed.datum (g : EchoFixed K e f o) : Datum K e f o := by
  have out := renew_output g.tests
  have v := g.renew
  have b := survey_change out.1 (fun x y z => (v x y z).symm)
  exact b.near.datum ((renew_fixed b).mp v)

theorem SurveyInput.echo (g : SurveyInput Q K e f o) :
    Agree (Echo K e f o) (Reapply K e f o) := by
  have d := move_tests g.near.tests g.near.edges
  have m := d.1.geometry
  obtain ⟨_,_,_,r⟩ := g.near.2.2.2
  exact fun x y z => (echo_restrict (r.origin g.near) x y z).trans
    (regenerate_renew m.spine m.anchor x y z)

theorem echo_iff : EchoFixed K e f o ↔ Datum K e f o := by
  refine ⟨EchoFixed.datum,fun d => ?_⟩
  have r := datum_input d
  exact ⟨datum_site d,⟨o,e,e,r.near.unit_row e⟩,fun x y z =>
    ((reapply_iff.mp d).2 x y z).trans (r.echo x y z).symm⟩

theorem echo_not_refutable (b : BareSite K e f o) (v : Agree K (Echo K e f o)) :
    ¬ ¬ Datum K e f o := fun deny => echo_nonempty v (fun h => deny (echo_iff.mp ⟨b,h,v⟩))

theorem echo_witness (b : BareSite K e f o) (v : Agree K (Echo K e f o)) (k : K x y z) :
    Datum K e f o := echo_iff.mp ⟨b,⟨x,y,z,k⟩,v⟩

theorem echo_once (g : SurveyInput Q K e f o) :
    let T := Echo K e f o
    Equivalent Q (KernelEdges T) ∧ EchoFixed T e f o ∧
      (Agree K T ↔ OrbitReturn Q K e f o) := by
  have same : Agree (Echo K e f o) (Renew Q e f o) :=
    fun x y z => (g.echo x y z).trans (reapply_renew g x y z)
  have out := renew_output g.near.tests
  have b := survey_change out.1 (fun x y z => (same x y z).symm)
  refine ⟨b.near.edges,echo_iff.mpr (b.near.datum ((renew_fixed b).mp same)),?_⟩
  exact Iff.trans ⟨fun h x y z => (h x y z).trans (same x y z),
    fun h x y z => (h x y z).trans (same x y z).symm⟩ (renew_fixed g)

#print axioms echo_nonempty
#print axioms EchoFixed.renew
#print axioms EchoFixed.datum
#print axioms SurveyInput.echo
#print axioms echo_iff
#print axioms echo_not_refutable
#print axioms echo_witness
#print axioms echo_once
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
