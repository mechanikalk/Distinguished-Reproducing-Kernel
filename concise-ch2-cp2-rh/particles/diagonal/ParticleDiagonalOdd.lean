import ParticleDiagonalSplit
import ParticleDiagonalEven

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

theorem particle_diagonal_square (w : rw_marked Q e o f M D₀ P)
    (su : NormAt Q e o s u) (ss : am_mul Q e o s s p)
    (uu : am_mul Q e o u u q) : NormAt Q e o p q := by
  obtain ⟨a,sa,au⟩ := su
  obtain ⟨b,aa,_⟩ := am_total w (am_star_axis w (am_star_rev w sa)) a
  exact ⟨b,ac_star_product w sa sa ss aa,aq_quad w au au ss aa uu⟩

/-- If u = s s* is nonzero and p = s², the two opposite samples
    determine the contribution of c and the combined odd terms.
    The same displacement acts on both components. -/
theorem particle_diagonal_odd (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (sg : SectionSpan Q e o (fun _ => True) K G')
    (diag : DiagonalPair Q e o F' G')
    (law : RayLaw Q e o F' x o b c d) (other : RayLaw Q e o G' x o B C D)
    (xx : ap_value Q e o x x n)
    (jb : JointNorm Q e o b B i) (jc : JointNorm Q e o c C j)
    (jd : JointNorm Q e o d D k) (su : NormAt Q e o s u) (nu : ¬ SameRow Q u o)
    (ss : am_mul Q e o s s p) (uj : am_mul Q e o u j a) :
    ∃ v V h H m, am_mul Q e o p d v ∧ am_mul Q e o p D V ∧
      IntrinsicSum Q b v h ∧ IntrinsicSum Q B V H ∧
      JointNorm Q e o h H m ∧ IntrinsicSum Q a m n := by
  have ru := ad_axis w uj
  obtain ⟨y,un,_⟩ := am_total w ru n
  obtain ⟨_,_,_,_,h,H,_,_,_,_,_,_,_,_,pc,pC,pd,pD,bv,BV,sh,sH,kl,KL,ay,az,AY,AZ,plus,minus⟩ :=
    particle_diagonal_opposite w kc two three sf sg diag law other xx su ss un
  obtain ⟨rb,rB⟩ := particle_diagonal_axes w jb
  obtain ⟨rd,rD⟩ := particle_diagonal_axes w jd
  obtain ⟨m,odd⟩ := particle_diagonal_total w
    (an_sum_axis w rb (am_closed w pd rd) bv) (an_sum_axis w rB (am_closed w pD rD) BV)
  obtain ⟨_,uu,_⟩ := am_total w ru u
  obtain ⟨_,ua,_⟩ := am_total w ru a
  obtain ⟨_,um,_⟩ := am_total w ru m
  have ev := particle_diagonal_scale w (particle_diagonal_square w su ss uu) jc pc pC
    (am_compose w uu uj ua)
  have od := particle_diagonal_scale w su odd sh sH um
  have total := particle_diagonal_balance w kl KL ay az AY AZ ev od plus minus
  obtain ⟨z,am⟩ := (an_group w).reversible.toProbeSum.total a m
  obtain ⟨_,uz,_⟩ := am_total w ru z
  have zn := (am_cancel w nu uz un).mpr ((an_group w).single (ag_distrib w am ua um uz) total)
  exact ⟨_,_,h,H,m,pd,pD,bv,BV,odd,(ag_rows w am_refl am_refl zn).mp am⟩

#print axioms particle_diagonal_square
#print axioms particle_diagonal_odd
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
