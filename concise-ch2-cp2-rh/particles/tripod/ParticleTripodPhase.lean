import ParticleMetricReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

variable {F' G' H' I' J' : X → X → Prop}

variable {A' B' C' D' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- The two opposite quarter turns, scaled by the inverse of a real
    square root of two, realize both signs. Skew adjointness and the
    common norm then force every other candidate to have their square. -/
theorem particle_tripod_phase (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r) (neg : IntrinsicSum Q e g o) :
    ∃ a b, am_star Q e o a b ∧ IntrinsicSum Q a b o ∧
      ¬ SameRow Q a o ∧ ¬ SameRow Q b o ∧ ¬ SameRow Q a b ∧
      ∀ c, (∃ C, am_star Q e o c C ∧ IntrinsicSum Q c C o ∧
        ∃ v, am_mul Q e o c C v ∧ am_mul Q e o r v e) ↔
        SameRow Q c a ∨ SameRow Q c b := by
  obtain ⟨u,self,uu⟩ := ro_add w (ro_unit w).1 (ro_unit w).1 two
  have nr := ri_two_live w two
  have nu : ¬ SameRow Q u o := fun zero => nr ((am_zero w uu).mpr (.inl zero))
  obtain ⟨h,rh,_,_,uh,_⟩ := am_inverse w (am_star_axis w self) nu
  have fixed := ro_inv_fixed w self uh rh
  obtain ⟨v,hh,_⟩ := am_total w rh h
  have rv := aq_quad w uh uh uu hh am_one_left
  obtain ⟨i,j,_,_,ii,_,ij,_,_,star,sum,_⟩ := an_quarter w neg
  obtain ⟨a,ih,_⟩ := am_total w (ad_axis w ii) h
  obtain ⟨b,jh,_⟩ := am_total w (am_star_axis w (am_star_rev w star)) h
  have adj := ac_star_product w star fixed ih jh
  have opp := ad_right w (an_group w) sum ih jh am_zero_left
  have ab := aq_quad w ij hh ih jh am_one_left
  have nv : ¬ SameRow Q v o := fun zero => am_one_live w ((am_zero w rv).mpr (.inr zero))
  have na : ¬ SameRow Q a o := fun zero => nv ((am_zero w ab).mpr (.inl zero))
  have nb : ¬ SameRow Q b o := fun zero => nv ((am_zero w ab).mpr (.inr zero))
  refine ⟨a,b,adj,opp,na,nb,fun same => na ((an_fixed w opp).mp same),?_⟩
  intro c
  constructor
  · rintro ⟨C,_,skew,k,ck,rk⟩
    have kv := (am_cancel w nr rk rv).mpr am_refl
    obtain ⟨z,vz,_⟩ := (an_group w).inverse v
    have square : ∀ x y, IntrinsicSum Q x y o → am_mul Q e o x y v →
        am_mul Q e o x x z := by
      intro x y xy prod
      have rx := ad_axis w prod
      obtain ⟨_,xx,_⟩ := am_total w rx x
      have opposite := ag_distrib w xy xx prod (am_zero_right w rx)
      exact am_move w xx am_refl am_refl (an_unique w (an_swap w opposite) vz)
    have cc := square c C skew (am_move w ck am_refl am_refl kv)
    rcases rr_square_split w cc (square a b opp ab) with same|other
    · exact .inl same
    exact .inr (an_unique w (an_swap w other) opp)
  rintro (ca|cb)
  · exact ⟨b,am_star_move w adj (am_rev ca) am_refl,
      (ag_rows w (am_rev ca) am_refl am_refl).mp opp,
      v,am_move w ab (am_rev ca) am_refl am_refl,rv⟩
  exact ⟨a,am_star_move w (am_star_rev w adj) (am_rev cb) am_refl,
    (ag_rows w (am_rev cb) am_refl am_refl).mp (an_swap w opp),
    v,am_move w (aq_comm w ab (am_star_axis w (am_star_rev w adj))) (am_rev cb) am_refl am_refl,rv⟩

#print axioms particle_tripod_phase
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
