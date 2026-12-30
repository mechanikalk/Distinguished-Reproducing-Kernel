import ParticleSharedReturn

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

variable {A' B' C' D' E' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- A probe of the auxiliary quadratic with coefficients (b,a,c)
    supplies a column of the mixture in order a,b,c. -/
theorem particle_mixing_column (w : rw_marked Q e o f M D₀ P)
    (ra : Aligned Q e a) (rb : Aligned Q e b) (rc : Aligned Q e c)
    (ri : Aligned Q e i) (mi : am_mul Q e o m i v) (ni : am_mul Q e o n i h)
    (read : Blend Q e o m e n o b a c o u) (iu : am_mul Q e o i u d) :
    ∃ A B C Y, am_mul Q e o a i A ∧ am_mul Q e o b v B ∧ am_mul Q e o c h C ∧
      IntrinsicSum Q B C Y ∧ IntrinsicSum Q A Y d := by
  obtain ⟨B,A,C,l,p,s,bv,ai,ch,oo,bc,al,ps⟩ :=
    particle_blend_scale w (particle_blend_swap w rb ra rc (am_null w) read)
      (aq_comm w mi ri) (am_one_right w ri) (aq_comm w ni ri) (am_zero_right w ri) iu
  have lo := am_congr w oo am_zero_left am_refl am_refl
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have sa := (an_group w).single ((ag_rows w am_refl lo am_refl).mp al) (zero A).2
  exact ⟨A,B,C,p,ai,bv,ch,bc,(ag_rows w sa am_refl am_refl).mp (an_swap w ps)⟩

/-- Three readings of one auxiliary graph simultaneously give all
    three coefficients. Scaling and addition use the recovered plane. -/
theorem particle_mixing_chart (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (row : BlockTwo Q e o f x e e e o) (left : BlockTwo Q e o f y m e n o)
    (right : BlockTwo Q e o f z n e m o)
    (ph : PowerSpace Q e o K r H') (pi : PowerSpace Q e o K r I')
    (pj : PowerSpace Q e o K r J')
    (h : SectionChart Q e o f H' i j k o)
    (s : SectionChart Q e o f I' A j C o)
    (u : SectionChart Q e o f J' B j D o)
    (mi : am_mul Q e o m i A) (ni : am_mul Q e o n i B)
    (nk : am_mul Q e o n k C) (mk : am_mul Q e o m k D)
    (ri : Aligned Q e i) (rj : Aligned Q e j) (rk : Aligned Q e k)
    (ra : Aligned Q e a) (rb : Aligned Q e b) (rc : Aligned Q e c)
    (pp : PowerSpace Q e o K r U') (fit : PlaneFit Q e o U' (BlockTwo Q e o f) b a c o)
    (xu : U' x E) (yv : U' y F) (zw : U' z G)
    (iv : am_mul Q e o i F R) (ju : am_mul Q e o j E S) (kw : am_mul Q e o k G T) :
    let mix := fun (H' I' J' : X → X → Prop) (a b c : X) =>
      SectionAdd Q (SectionScale Q e o a H')
        (SectionAdd Q (SectionScale Q e o b I') (SectionScale Q e o c J'))
    PowerSpace Q e o K r (mix H' I' J' a b c) ∧ SectionChart Q e o f (mix H' I' J' a b c) R S T o := by
  intro mix
  obtain ⟨a₁,b₁,c₁,p₁,ai,bA,cB,bc₁,sum₁⟩ := particle_mixing_column w ra rb rc ri mi ni
    (particle_cyclic_read w kc two three pp yv fit left) iv
  obtain ⟨a₂,b₂,c₂,p₂,aj,bj,cj,bc₂,sum₂⟩ := particle_mixing_column w ra rb rc rj
    am_one_left am_one_left (particle_cyclic_read w kc two three pp xu fit row) ju
  obtain ⟨a₃,b₃,c₃,p₃,ak,bC,cD,bc₃,sum₃⟩ := particle_mixing_column w ra rb rc rk nk mk
    (particle_cyclic_read w kc two three pp zw fit right) kw
  have space := (particle_power_space w kc lp r).2.1
  have oo := ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1
  have ca := particle_chart_scale w h ai aj ak (am_zero_right w ra)
  have cb := particle_chart_scale w s bA bj bC (am_zero_right w rb)
  have cc := particle_chart_scale w u cB cj cD (am_zero_right w rc)
  exact ⟨space.2 _ _ (space.1 a _ ra ph) (space.2 _ _ (space.1 b _ rb pi) (space.1 c _ rc pj)),
    particle_chart_add w ca (particle_chart_add w cb cc bc₁ bc₂ bc₃ oo) sum₁ sum₂ sum₃ oo⟩

#print axioms particle_mixing_column
#print axioms particle_mixing_chart
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
