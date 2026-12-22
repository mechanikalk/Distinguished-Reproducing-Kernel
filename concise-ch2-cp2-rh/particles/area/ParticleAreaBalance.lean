import ParticleAreaOrder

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

/-- In one coordinate, add the two composition orders. The
    off-diagonal terms exchange places and cancel. Adding the
    square then cancels the three remaining products. -/
theorem particle_area_balance (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (jk : IntrinsicSum Q J W h) (ih : IntrinsicSum Q I h o)
    (ia : am_mul Q e o I a A) (ja : am_mul Q e o J a C)
    (ab : IntrinsicSum Q a B u) (ad : IntrinsicSum Q a D v)
    (isq : am_mul Q e o I A E) (wi : am_mul Q e o W A F) (ij : am_mul Q e o I C G)
    (sq : ∃ m, IntrinsicSum Q s E m ∧ IntrinsicSum Q m B u)
    (first : ∃ m, IntrinsicSum Q p F m ∧ IntrinsicSum Q m D u)
    (second : ∃ m, IntrinsicSum Q q G m ∧ IntrinsicSum Q m B v)
    (pq : IntrinsicSum Q p q x) (xs : IntrinsicSum Q x s y) :
    am_mul Q e o t a y := by
  have law := an_group w
  have sum := law.reversible.toProbeSum.total
  have zero := law.reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨_,se,mb⟩ := sq
  have sa := (ag_rows w am_refl am_refl (law.cancel (an_swap w mb) (an_swap w ab) am_refl)).mp se
  obtain ⟨l,pf,ld⟩ := first
  obtain ⟨m,qg,mb'⟩ := second
  obtain ⟨n,lm⟩ := sum l m
  obtain ⟨_,db⟩ := sum D B
  obtain ⟨_,uv⟩ := sum u v
  obtain ⟨_,aa⟩ := sum a a
  have twice := law.cancel (an_swap w (raq_medial w ld mb' lm db uv))
    (an_swap w (raq_medial w ab ad aa (an_swap w db) uv)) am_refl
  obtain ⟨b,ha,_⟩ := am_total w (an_sum_axis w (ad_axis w ja) (ad_axis w wi) jk) A
  have fg := an_swap w (ad_right w law jk (raq_cross w ia ja ij) wi ha)
  have eb := ad_right w law ih isq ha am_zero_left
  have xn := raq_medial w pf qg pq fg lm
  have xa := (ag_rows w am_refl am_refl twice).mp xn
  obtain ⟨_,dbl,_⟩ := am_total w (an_sum_axis w am_unit am_unit two) a
  have dbl' := am_move w dbl am_refl am_refl (law.single ((ri_double w two).mp dbl) aa)
  obtain ⟨_,ta,_⟩ := am_total w (an_sum_axis w (ad_axis w dbl) am_unit three) a
  have total := ad_right w law three dbl' am_one_left ta
  exact am_move w ta am_refl am_refl (am_rev (law.single (zero y).2
    (raq_medial w xa sa xs (an_swap w eb) total)))

#print axioms particle_area_balance
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
