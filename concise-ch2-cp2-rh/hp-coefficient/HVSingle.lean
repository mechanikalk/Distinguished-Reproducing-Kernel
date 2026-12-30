import HVSequence

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f i q z s s' : X}
variable {u h v g U H V G u' h' v' g' U' H' V' G' : X}
variable {C : X → X → X → X → X → X → X → X → X → X → Prop}

/-- On a fixed order both shifts can be supplied independently,
    including the case when they agree. -/
theorem hv_total (w : rw_marked Q e o f M D P) (seq : HVSequence Q e o i q C)
    (rz : Aligned Q e z) (rs : Aligned Q e s) :
    ∃ u h v g U H V G, C z s u h v g U H V G := by
  refine seq (fun _ T => ∃ u h v g U H V G, T z s u h v g U H V G)
    ⟨e,o,o,e,o,o,o,o,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ ?_
  rintro _ T _ _ _ ⟨u,h,v,g,U,H,V,G,old⟩ _ _ pn
  have rn := (norm_pair_axis w pn).1
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨x,j,one⟩ := norm_step_total w rz rn u h
  obtain ⟨y,k,two⟩ := norm_step_total w rz rn v g
  obtain ⟨a,hu⟩ := plus H u
  obtain ⟨b,gv⟩ := plus G v
  obtain ⟨X₁,J,left⟩ := norm_step_total w rs rn U a
  obtain ⟨Y,K,right⟩ := norm_step_total w rs rn V b
  exact ⟨x,j,y,k,X₁,J,Y,K,u,h,v,g,U,H,V,G,old,⟨one,a,hu,left⟩,two,b,gv,right⟩

/-- The four original entries depend only on the first shift. -/
theorem hv_base (w : rw_marked Q e o f M D P) (seq : HVSequence Q e o i q C)
    (one : C z s u h v g U H V G) (two : C z s' u' h' v' g' U' H' V' G') :
    SameRow Q u u' ∧ SameRow Q h h' ∧ SameRow Q v v' ∧ SameRow Q g g' := by
  refine seq (fun _ T => ∀ {u h v g U H V G u' h' v' g' U' H' V' G'},
    T z s u h v g U H V G → T z s' u' h' v' g' U' H' V' G' →
    SameRow Q u u' ∧ SameRow Q h h' ∧ SameRow Q v v' ∧ SameRow Q g g')
    ?_ ?_ one two
  · rintro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨rfl,rfl,rfl,rfl,_⟩ ⟨rfl,rfl,rfl,rfl,_⟩
    exact ⟨am_refl,am_refl,am_refl,am_refl⟩
  rintro _ T _ _ _ ih _ _ _ x j y k X₁ J Y K x' j' y' k' X₂ J' Y' K'
    ⟨u,h,v,g,U,H,V,G,old,left,right⟩ ⟨u',h',v',g',U',H',V',G',old',left',right'⟩
  obtain ⟨uu,hh,vv,gg⟩ := ih old old'
  have first := hj_step_unique w left.1 left'.1 uu hh
  exact ⟨first.1,first.2,hj_step_unique w right.1 right'.1 vv gg⟩

/-- Fixing both shifts also determines all four change readings by rows. -/
theorem hv_single (w : rw_marked Q e o f M D P) (seq : HVSequence Q e o i q C)
    (one : C z s u h v g U H V G) (two : C z s u' h' v' g' U' H' V' G') :
    SameRow Q u u' ∧ SameRow Q h h' ∧ SameRow Q v v' ∧ SameRow Q g g' ∧
    SameRow Q U U' ∧ SameRow Q H H' ∧ SameRow Q V V' ∧ SameRow Q G G' := by
  obtain ⟨uu,hh,vv,gg⟩ := hv_base w seq one two
  refine ⟨uu,hh,vv,gg,?_⟩
  refine (seq (fun a T => HVSequence Q e o i a T ∧
    (∀ {u h v g U H V G u' h' v' g' U' H' V' G'},
      T z s u h v g U H V G → T z s u' h' v' g' U' H' V' G' →
      SameRow Q U U' ∧ SameRow Q H H' ∧ SameRow Q V V' ∧ SameRow Q G G'))
    ?_ ?_).2 one two
  · refine ⟨fun _ start _ => start,?_⟩
    rintro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨_,_,_,_,rfl,rfl,rfl,rfl⟩ ⟨_,_,_,_,rfl,rfl,rfl,rfl⟩
    exact ⟨am_refl,am_refl,am_refl,am_refl⟩
  rintro a T p b n ⟨prev,ih⟩ hp pa pn
  refine ⟨fun _ start step => step a T p b n (prev _ start step) hp pa pn,?_⟩
  rintro x j y k X₁ J Y K x' j' y' k' X₂ J' Y' K'
    ⟨u,h,v,g,U,H,V,G,old,⟨_,_,hu,left⟩,_,_,gv,right⟩
    ⟨u',h',v',g',U',H',V',G',old',⟨_,_,hu',left'⟩,_,_,gv',right'⟩
  obtain ⟨sameU,sameH,sameV,sameG⟩ := ih old old'
  obtain ⟨urow,_,vrow,_⟩ := hv_base w prev old old'
  have ha := (an_group w).single ((ag_rows w sameH urow am_refl).mp hu) hu'
  have gb := (an_group w).single ((ag_rows w sameG vrow am_refl).mp gv) gv'
  have first := hj_step_unique w left left' sameU ha
  exact ⟨first.1,first.2,hj_step_unique w right right' sameV gb⟩

#print axioms hv_total
#print axioms hv_base
#print axioms hv_single
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
