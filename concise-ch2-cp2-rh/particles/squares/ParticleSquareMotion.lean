import ParticlePairReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

variable {F' G' H' I' J' : X → X → Prop}

variable {A' B' C' D' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Exact agreement on both outputs is itself a common motion.
    Requiring even one-way containment of a motion in this comparison
    already determines its entire graph. -/
theorem particle_square_motion (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (first : PairResolution Q e o F' G') (second : PairResolution Q e o A' B') :
    ∃ R', TableAction K R' ∧ TableAction L R' ∧
      (∀ x y, R' x y ↔ ∀ z, (F' x z ↔ A' y z) ∧ (G' x z ↔ B' y z)) ∧
      ∀ S', TableAction K S' →
        (∀ x y, S' x y → ∀ z, (F' x z ↔ A' y z) ∧ (G' x z ↔ B' y z)) →
          Equivalent R' S' := by
  obtain ⟨u,v,basis,fu,gv⟩ := (particle_resolution_labels w kc lp).mp first
  obtain ⟨i,j,target,ai,bj⟩ := (particle_resolution_labels w kc lp).mp second
  obtain ⟨R',ck,cl,ui,vj⟩ := frame_action w kc lp basis target
  have agrees : ∀ x y, R' x y → ∀ z, (F' x z ↔ A' y z) ∧ (G' x z ↔ B' y z) := by
    intro x y xy z
    exact ⟨(fu x z).trans ((particle_primitive_move w kc lp ck ui x y xy z).trans (ai y z).symm),
      (gv x z).trans ((particle_primitive_move w kc lp ck vj x y xy z).trans (bj y z).symm)⟩
  have exactGraph : ∀ x y, R' x y ↔ ∀ z, (F' x z ↔ A' y z) ∧ (G' x z ↔ B' y z) := by
    intro x y
    refine ⟨agrees x y,?_⟩
    intro matchAll
    obtain ⟨p,xp⟩ := ck.total x
    obtain ⟨a,fa⟩ := first.1.1 x
    obtain ⟨b,gb⟩ := first.2.1.1 x
    have py := frame_separates w target
      ((ai p a).mp ((agrees x p xp a).1.mp fa)) ((ai y a).mp ((matchAll a).1.mp fa))
      ((bj p b).mp ((agrees x p xp b).2.mp gb)) ((bj y b).mp ((matchAll b).2.mp gb))
    exact ck.respects am_refl ((hs_point_rows w kc lp p y).2.mp py) xp
  refine ⟨R',ck,cl,exactGraph,?_⟩
  intro S' sk all
  have back : ∀ x y, R' x y → S' x y := by
    intro x y xy
    obtain ⟨p,xp⟩ := sk.total x
    have py := (hs_action_linear w kc lp ck).2.1 ((exactGraph x p).mpr (all x p xp)) xy
    exact sk.respects am_refl ((hs_point_rows w kc lp p y).2.mp py) xp
  exact frame_action_unique w kc lp target ck sk ui vj (back u i ui) (back v j vj)

#print axioms particle_square_motion
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
