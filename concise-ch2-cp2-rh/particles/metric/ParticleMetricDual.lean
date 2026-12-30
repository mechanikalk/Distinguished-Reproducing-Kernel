import ParticleMetricPair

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

/-- Cancel a live scalar on the section and on its evaluated value
    at the same time. -/
theorem particle_metric_divide (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (pu : PowerSpace Q e o K r U') (rp : Aligned Q e p) (np : ¬ SameRow Q p o)
    (pair : ColumnPair Q e o K r (SectionScale Q e o p U') I' b) :
    ∃ a, ColumnPair Q e o K r U' I' a ∧ am_mul Q e o p a b := by
  obtain ⟨q,rq,_,_,pq,qp,_⟩ := am_inverse w rp np
  obtain ⟨a,qb,_⟩ := am_total w rq b
  have eq : Equivalent (SectionScale Q e o q (SectionScale Q e o p U')) U' := by
    intro x y
    constructor
    · rintro ⟨z,⟨v,uv,pv⟩,qz⟩
      exact particle_section_rows w kc pu.1 uv (am_assoc w qp pv am_one_left qz)
    intro hit
    obtain ⟨v,pv,_⟩ := am_total w rp y
    exact ⟨v,⟨y,hit,pv⟩,particle_reassociate w qp pv am_one_left⟩
  exact ⟨a,particle_metric_move (particle_metric_scale pair qb) eq am_refl,
    particle_reassociate w pq qb am_one_left⟩

/-- Apply the same combination to the conjugates of the three values
    of an arbitrary test section. -/
theorem particle_metric_dual (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (ca : QuadraticColumn Q e o K r x A') (cb : QuadraticColumn Q e o K r y B')
    (cc : QuadraticColumn Q e o K r z C')
    (eq : Equivalent (SectionAdd Q (SectionScale Q e o s A')
      (SectionScale Q e o g (SectionAdd Q A' (SectionAdd Q B' C'))))
      (SectionScale Q e o p U'))
    (pu : PowerSpace Q e o K r U') (rp : Aligned Q e p) (np : ¬ SameRow Q p o)
    (ix : I' x a) (iy : I' y b) (iz : I' z c)
    (sa : am_star Q e o a A) (sb : am_star Q e o b B) (sc : am_star Q e o c C)
    (bc : IntrinsicSum Q B C u) (sum : IntrinsicSum Q A u v)
    (sv : am_mul Q e o s A h) (gv : am_mul Q e o g v i) (hi : IntrinsicSum Q h i j) :
    ∃ z, ColumnPair Q e o K r U' I' z ∧ am_mul Q e o p z j := by
  have xa := particle_metric_base ca ix sa
  have yb := particle_metric_base cb iy sb
  have zc := particle_metric_base cc iz sc
  have all := particle_metric_add xa (particle_metric_add yb zc bc) sum
  have pair := particle_metric_add (particle_metric_scale xa sv) (particle_metric_scale all gv) hi
  exact particle_metric_divide w kc pu rp np (particle_metric_move pair eq am_refl)

/-- The column expansion exists for every second argument, without
    supposing that a pairing is already available. -/
theorem particle_metric_live (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ca : QuadraticColumn Q e o K r x A') (cb : QuadraticColumn Q e o K r y B')
    (cc : QuadraticColumn Q e o K r z C')
    (eq : Equivalent (SectionAdd Q (SectionScale Q e o s A')
      (SectionScale Q e o g (SectionAdd Q A' (SectionAdd Q B' C'))))
      (SectionScale Q e o p U'))
    (pu : PowerSpace Q e o K r U') (rp : Aligned Q e p) (np : ¬ SameRow Q p o)
    (rs : Aligned Q e s) (neg : IntrinsicSum Q e g o) (pi : PowerSpace Q e o K r I') :
    ∃ z, ColumnPair Q e o K r U' I' z := by
  obtain ⟨a,ix⟩ := (particle_span w kc two three pi.1 x).1
  obtain ⟨b,iy⟩ := (particle_span w kc two three pi.1 y).1
  obtain ⟨c,iz⟩ := (particle_span w kc two three pi.1 z).1
  obtain ⟨A,_,sa,_⟩ := am_star_total w (particle_section_aligned w kc pi.1 ix)
  obtain ⟨B,_,sb,_⟩ := am_star_total w (particle_section_aligned w kc pi.1 iy)
  obtain ⟨C,_,sc,_⟩ := am_star_total w (particle_section_aligned w kc pi.1 iz)
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨u,bc⟩ := add B C
  obtain ⟨v,sum⟩ := add A u
  obtain ⟨h,sv,_⟩ := am_total w rs A
  obtain ⟨i,gv,_⟩ := am_total w (an_axis w neg).1 v
  obtain ⟨j,hi⟩ := add h i
  obtain ⟨z,val,_⟩ := particle_metric_dual w kc ca cb cc eq pu rp np ix iy iz sa sb sc bc sum sv gv hi
  exact ⟨z,val⟩

#print axioms particle_metric_divide
#print axioms particle_metric_dual
#print axioms particle_metric_live
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
