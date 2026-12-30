import ParticleTripodPoint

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

/-- Pair an arbitrary vanishing combination with each member.
    This also excludes collapsed or proportional orbits. -/
theorem particle_tripod_independent (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (all : ∀ H' I', PowerSpace Q e o K r H' → PowerSpace Q e o K r I' →
      ∃ a, ColumnPair Q e o K r H' I' a)
    (ph : PowerSpace Q e o K r H') (pi : PowerSpace Q e o K r I')
    (pj : PowerSpace Q e o K r J')
    (hi : ColumnPair Q e o K r H' I' o) (ij : ColumnPair Q e o K r I' J' o)
    (jh : ColumnPair Q e o K r J' H' o) (ih : ColumnPair Q e o K r I' H' o)
    (ji : ColumnPair Q e o K r J' I' o) (hj : ColumnPair Q e o K r H' J' o)
    (nl : ¬ SameRow Q l o)
    (hh : ColumnPair Q e o K r H' H' l) (ii : ColumnPair Q e o K r I' I' l)
    (jj : ColumnPair Q e o K r J' J' l) :
    ∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
        (∀ x, SectionAdd Q (SectionScale Q e o a H')
          (SectionAdd Q (SectionScale Q e o b I') (SectionScale Q e o c J')) x o) →
        SameRow Q a o ∧ SameRow Q b o ∧ SameRow Q c o := by
  intro a b c ra rb rc blank
  let F' := SectionAdd Q (SectionScale Q e o a H')
    (SectionAdd Q (SectionScale Q e o b I') (SectionScale Q e o c J'))
  have space := particle_power_space w kc lp r
  have mul := space.2.1.1
  have add := space.2.1.2
  have pf : PowerSpace Q e o K r F' :=
    add _ _ (mul a _ ra ph) (add _ _ (mul b _ rb pi) (mul c _ rc pj))
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have test : ∀ G' a b, PowerSpace Q e o K r G' → am_mul Q e o a l b →
      ColumnPair Q e o K r F' G' b → SameRow Q a o := by
    intro G' a b pg ab value
    have vanish := (particle_metric_separation w kc lp two three all pf).mpr blank G' pg
    exact ((am_zero w ab).mp (particle_metric_single w kc lp two three all pg value vanish)).elim
      (fun ao => ao) (fun lo => (nl lo).elim)
  obtain ⟨u,al,_⟩ := am_total w ra l
  obtain ⟨v,bl,_⟩ := am_total w rb l
  obtain ⟨p,cl,_⟩ := am_total w rc l
  have az := am_zero_right w ra
  have bz := am_zero_right w rb
  have cz := am_zero_right w rc
  exact ⟨test H' a u ph al (particle_metric_add (particle_metric_scale hh al)
      (particle_metric_add (particle_metric_scale ih bz) (particle_metric_scale jh cz) (zero o).1) (zero u).2),
    test I' b v pi bl (particle_metric_add (particle_metric_scale hi az)
      (particle_metric_add (particle_metric_scale ii bl) (particle_metric_scale ji cz) (zero v).2) (zero v).1),
    test J' c p pj cl (particle_metric_add (particle_metric_scale hj az)
      (particle_metric_add (particle_metric_scale ij bz) (particle_metric_scale jj cl) (zero p).1) (zero p).1)⟩

#print axioms particle_tripod_independent
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
