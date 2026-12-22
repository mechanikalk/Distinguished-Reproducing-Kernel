import ParticleFactorSix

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

/-- The phase difference has norm three. Compare the two unit
    phases, their unit sum and their difference by the same
    parallelogram identity used in diagonal recovery. -/
theorem particle_factor_gap (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (pair : SixthPair Q e o a b) :
    ∃ d, IntrinsicSum Q b d a ∧ NormAt Q e o d t ∧
      (∃ k q s z y, IntrinsicSum Q e t k ∧ hs_read Q e o true e d e o q s ∧
        IntrinsicSum Q q s e ∧ am_mul Q e o k s e ∧ am_mul Q e o k q t ∧
        K d d z ∧ rball Q e o y ∧ ap_value Q e o y y q ∧ L y y z) ∧
      ∃ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop)
        (R : (α → X) → (α → X) → Prop), IndexSum Q o I F ∧ GraphNull Q e o K L d I F R := by
  obtain ⟨star,line,_⟩ := particle_factor_six w pair
  have law := an_group w
  obtain ⟨d,bd⟩ := law.reversible.onto b a
  have ra := ad_axis w pair.2.2
  have rd := az_diff_axis w pair.1 ra bd
  obtain ⟨m,nd⟩ := scalar_norm w rd
  obtain ⟨k,bk⟩ := law.reversible.onto b o
  have ak := ro_back w (an_swap w bd) bk
  have na : NormAt Q e o a e := ⟨b,star,pair.2.2⟩
  have nb : NormAt Q e o b e := ⟨a,am_star_rev w star,am_reverse w pair.2.2⟩
  obtain ⟨c,rc,cm⟩ := particle_diagonal_even_axis w bk pair.2.1 ak na nb
    ⟨e,am_star_one,am_one_left⟩ nd two
  obtain ⟨n,four⟩ := law.reversible.toProbeSum.total t e
  have dbl := az_rotate w three two four
  have mt := law.cancel (defect_assoc w rc cm dbl) (an_swap w four) am_refl
  obtain ⟨I,F,l,index,_,graph⟩ := graph_line_witness w kc lp ra pair.2.1 bd line
  obtain ⟨h,dh,prod⟩ := nd
  have norm : NormAt Q e o d t := ⟨h,dh,am_move w prod am_refl am_refl mt⟩
  obtain ⟨z,cell,_⟩ := (compact_entries w kc).2.2 d
  obtain ⟨j,_,_,_,u,q,s,_,y,_,_,_,dd,ej,_,read,qs,us,uq,_,_,_,_,ball,yq,hit,_⟩ :=
    particle_reversal w kc lp two three cell
  have jt := ap_unique w dd (norm_pair_axis w norm)
  exact ⟨d,bd,norm,⟨u,q,s,z,y,(ag_rows w am_refl jt am_refl).mp ej,read,qs,us,
    am_move w uq am_refl am_refl jt,cell,ball,yq,hit⟩,X,I,F,_,index,graph⟩

#print axioms particle_factor_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
