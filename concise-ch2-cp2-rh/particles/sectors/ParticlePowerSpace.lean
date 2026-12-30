import ParticleSector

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

/-- Every simultaneous symmetry transports each order into itself.
    The scalar compatibility is a consequence of table preservation. -/
theorem particle_power_space (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (j : X) :
    SharedSpace Q e o K L (PowerSpace Q e o K j) := by
  refine ⟨fun _ h => h.1,⟨?_,?_⟩,?_,?_⟩
  · rintro a F' ra ⟨sec,power⟩
    refine ⟨fun _ col mul add eq => mul a _ ra (sec _ col mul add eq),?_⟩
    rintro s x y z sx ⟨m,fm,am⟩
    obtain ⟨u,v,su,um,fy⟩ := power _ _ _ _ sx fm
    obtain ⟨_,uz,_⟩ := am_total w (ad_axis w um) z
    exact ⟨u,_,su,uz,v,fy,raq_cross w um am uz⟩
  · rintro F' G' ⟨sec,power⟩ ⟨sec',power'⟩
    refine ⟨fun _ col mul add eq => add _ _ (sec _ col mul add eq) (sec' _ col mul add eq),?_⟩
    rintro s x y z sx ⟨m,p,fm,gp,mp⟩
    obtain ⟨u,_,su,um,fy⟩ := power _ _ _ _ sx fm
    obtain ⟨_,_,sv,vp,gy⟩ := power' _ _ _ _ sx gp
    obtain ⟨v,uz,_⟩ := am_total w (ad_axis w um) z
    exact ⟨u,v,su,uz,_,_,fy,gy,ag_distrib w mp um
      (am_move w vp (rpow_unique w sv su) am_refl am_refl) uz⟩
  · rintro F' G' ⟨sec,power⟩ same
    refine ⟨fun _ col mul add eq => eq _ _ (sec _ col mul add eq) same,?_⟩
    intro s x y z sx hit
    obtain ⟨_,v,su,uz,fy⟩ := power _ _ _ _ sx ((same x z).mpr hit)
    exact ⟨_,v,su,uz,(same y v).mp fy⟩
  rintro R' F' G' kr _ ⟨sec,power⟩ mv
  have pull := section_pull (B:=fun _ => True) kr (fun _ => Iff.rfl) sec
  refine ⟨fun _ col mul add eq => eq _ _ (pull.1 _ col mul add eq)
    (fun x z => (section_graph kr mv x z).symm),?_⟩
  intro s x y z sx hit
  obtain ⟨a,ax⟩ := kr.onto x
  obtain ⟨b,by'⟩ := kr.onto y
  have sa := (hs_action_linear w kc lp (hs_action_reverse kr)).2.2.2 ax by' sx
  obtain ⟨u,v,su,uz,fb⟩ := power _ _ _ _ sa ((mv ax z).mpr hit)
  exact ⟨u,v,su,uz,(mv by' v).mp fb⟩

theorem particle_space_both (first : SharedSpace Q e o K L 𝒮)
    (second : SharedSpace Q e o K L 𝒯) :
    SharedSpace Q e o K L (fun F' => 𝒮 F' ∧ 𝒯 F') :=
  ⟨fun _ h => first.1 _ h.1,
    ⟨fun _ _ ra h => ⟨first.2.1.1 _ _ ra h.1,second.2.1.1 _ _ ra h.2⟩,
     fun _ _ h g => ⟨first.2.1.2 _ _ h.1 g.1,second.2.1.2 _ _ h.2 g.2⟩⟩,
    fun _ _ h eq => ⟨first.2.2.1 _ _ h.1 eq,second.2.2.1 _ _ h.2 eq⟩,
    fun _ _ _ kr lr h mv => ⟨first.2.2.2 _ _ _ kr lr h.1 mv,second.2.2.2 _ _ _ kr lr h.2 mv⟩⟩

#print axioms particle_power_space
#print axioms particle_space_both
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
