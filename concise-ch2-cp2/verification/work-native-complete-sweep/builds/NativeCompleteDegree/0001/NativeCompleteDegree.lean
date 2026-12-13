import NativeCompleteFreedom
import NativeCompleteIndex

/-! The index is observable at a single diagonal. The full projection return selects exactly the third generated successor. -/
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

theorem degree_diagonal (p : Spine Q e f o) (a : Anchor Q e) (c : Abelian Q e f)
    (two : Plus Q e f e e h) (m : SuccessorPoint Q e j) (z : X) :
    AtIndex Q e f o j e e z ↔ Projective.exponent Q e h j z := by
  obtain ⟨t,s,hj⟩ := successor_clock p a c two m
  have ar := shear_arithmetic p a c
  obtain ⟨_,_,_,one⟩ := ar.iterate two.1 hj.2.mark
  refine (clock_index p a c two hj _ _ _).symm.trans
    ((at_diagonal p a c two s _).trans ?_)
  exact ⟨fun eq => eq.symm ▸ hj,fun r =>
    (one _ ((ar.powers _ _ _).mpr r)).trans (one _ ((ar.powers _ _ _).mpr hj)).symm⟩

theorem degree_unique (p : Spine Q e f o) (a : Anchor Q e) (c : Abelian Q e f)
    (mj : SuccessorPoint Q e j) (mk : SuccessorPoint Q e k)
    (g : Agree (AtIndex Q e f o j) (AtIndex Q e f o k)) : j=k := by
  obtain ⟨_,two⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin
    (show Radial Q e e from .inl rfl) (.inl rfl)
  obtain ⟨t,_,hj⟩ := successor_clock p a c two mj
  have hv := (g e e t).mp ((degree_diagonal p a c two mj t).mpr hj)
  exact panel_clock_injective p a two hj ((degree_diagonal p a c two mk t).mp hv)

theorem SurveyInput.unique_index (g : SurveyInput Q K e f o) :
    ∃ j, SuccessorPoint Q e j ∧ Agree K (AtIndex Q e f o j) ∧
      ∀ k, SuccessorPoint Q e k → Agree K (AtIndex Q e f o k) → k=j := by
  obtain ⟨j,r,v⟩ := (survey_index.mp g).2
  have u := g.near
  exact ⟨j,r,v,fun _ m k => degree_unique u.spine u.anchor u.abelian m r
    (fun x y z => (k x y z).symm.trans (v x y z))⟩

theorem degree_selection (g : SurveyInput Q K e f o) (two : Plus Q e f e e h)
    (mj : SuccessorPoint Q e j) (v : Agree K (AtIndex Q e f o j)) :
    OrbitReturn Q K e f o ↔ Plus Q e f h e j := by
  have u := g.near
  have p := u.spine
  have a := u.anchor
  have c : Abelian Q e f := u.abelian
  obtain ⟨_,_,t,r⟩ := u.2.2.2
  have value := (degree_diagonal p a c two mj t).mp ((v e e t).mp ((r.diagonal u t).mpr rfl))
  obtain ⟨s,stop,_,all⟩ := end_exists p a c two
  refine (return_clock g r).trans ((exhaustion_iff p a c t).trans ?_)
  constructor
  · intro m
    obtain ⟨_,sq⟩ := p.product two.1 two.1
    obtain ⟨_,cu⟩ := p.product (product_axis sq) two.1
    have eq := (transferStop_iff p a c two sq cu).mp m
    have eq' := (transferStop_iff p a c two sq cu).mp stop.1
    exact (all j).mp (eq.trans eq'.symm ▸ value)
  intro length
  have ar := shear_arithmetic p a c
  obtain ⟨_,_,_,one⟩ := ar.iterate two.1 value.2.mark
  have eq := (one _ ((ar.powers _ _ _).mpr ((all j).mpr length))).trans
    (one _ ((ar.powers _ _ _).mpr value)).symm
  exact eq ▸ stop.1

#print axioms degree_diagonal
#print axioms degree_unique
#print axioms SurveyInput.unique_index
#print axioms degree_selection
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
