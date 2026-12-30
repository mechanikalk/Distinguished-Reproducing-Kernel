import ParticleSectorMotion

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

/-- Rotate the chosen coefficient of the unit column to every
    direction. Absorb a change of length on the label side by
    the conjugate scalar on the input side. This also works at zero. -/
theorem particle_space_columns (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (π : X → X → X → X → X)
    (space : SharedSpace Q e o K L 𝒮) (mem : 𝒮 F') (power : SectionPower Q e o F' j)
    (cj : rc_count Q e o j)
    (take : ∀ x a b c d, RayLaw Q e o (fun u z => K u e z) x a b c d → F' x (π a b c d))
    (y : X) : ∃ G', 𝒮 G' ∧ ∀ x, ∃ a b c d, RayLaw Q e o (fun u z => K u y z) x a b c d ∧ G' x (π a b c d) := by
  obtain ⟨R',s,u,kr,lr,eu,su⟩ := particle_label_orbit w kc lp y
  obtain ⟨m,rm,sm,_⟩ := am_star_total w (ad_axis w su)
  obtain ⟨p,rp,pow,_⟩ := rpow_total w rm cj
  have sec := space.1 F' mem
  obtain ⟨H',_,mv⟩ := section_image (B:=fun _ => True) kr (fun _ => Iff.rfl) sec
  have hh := space.2.2.2 R' F' H' kr lr mem mv
  refine ⟨SectionScale Q e o p H',space.2.1.1 p H' rp hh,?_⟩
  intro x
  obtain ⟨v,vx⟩ := kr.onto x
  obtain ⟨l,ve,_⟩ := ap_total w v e
  have xu := (hs_action_linear w kc lp kr).1 vx eu ve
  obtain ⟨z,mv',_⟩ := am_total w rm v
  obtain ⟨a,ml,_⟩ := am_total w rm l
  have xy := aq_second w xu sm su ml
  have ze := ap_linear w ve mv' ml
  have rt := an_sum_axis w (an_sum_axis w am_unit am_unit two) am_unit three
  obtain ⟨h,ah,_⟩ := am_total w xy.1 a
  obtain ⟨d,ad,_⟩ := am_total w xy.1 h
  obtain ⟨b,ta,_⟩ := am_total w rt a
  obtain ⟨c,th,_⟩ := am_total w rt h
  have fz := take z e b c d (particle_column_law w kc two three ze ah ad ta th)
  obtain ⟨q,fq⟩ := (particle_span w kc two three sec v).1
  obtain ⟨_,pb,fb⟩ := particle_power_gain w power pow _ _ _ mv' fq
  exact ⟨e,b,c,d,particle_column_law w kc two three xy ah ad ta th,
    q,(mv vx q).mp fq,am_move w pb am_refl am_refl (particle_section_single w kc two three sec fb fz)⟩

#print axioms particle_space_columns
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
