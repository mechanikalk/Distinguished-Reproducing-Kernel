import ParticleTogetherOdd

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

/-- Apply the trace test first at a pair and then at its forward
    image. The backward image is opposite to the second forward
    image, so any gain other than the unit forces a sign change. -/
theorem particle_together_minus (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (neg : IntrinsicSum Q e g o)
    (split : SplitMotion Q K B' R') (ks : TableAction K S')
    (inv : ∀ u v, R' u v ↔ S' v u)
    (c : Coupling Q e o t K Φ)
    (tr : CoupledTrace Q e o R' S' Φ q) (ne : ¬ SameRow Q q e) :
    ∀ x y u v a b, R' x u → R' y v → Φ x y a → Φ u v b → IntrinsicSum Q a b o := by
  obtain ⟨T',kt,back⟩ := split.2.2
  have undo := particle_factor_inverse w kc lp split.1 kt back
  have step : ∀ x y z, R' x y → R' y z → IntrinsicSum Q x z y :=
    fun x y z xy yz => an_swap w (back y z x yz ((undo x y).mp xy))
  intro x y u v a b xu yv xa ub
  obtain ⟨p,xp⟩ := ks.total x
  obtain ⟨l,yl⟩ := ks.total y
  obtain ⟨m,um⟩ := split.1.total u
  obtain ⟨n,vn⟩ := split.1.total v
  have pm := particle_factor_three w step ((inv p x).mpr xp) xu um
  have ln := particle_factor_three w step ((inv l y).mpr yl) yv vn
  obtain ⟨i,pi'⟩ := (particle_span w kc two three (c.2.1 p) l).1
  obtain ⟨j,mj⟩ := (particle_span w kc two three (c.2.1 m) n).1
  obtain ⟨s,bi⟩ := (an_group w).reversible.toProbeSum.total b i
  obtain ⟨t',ja⟩ := (an_group w).reversible.toProbeSum.total j a
  have qa := tr x y u v p l a b i s xu yv xp yl xa ub pi' bi
  have qb := tr u v m n x y b j a t' um vn ((inv x u).mp xu) ((inv y v).mp yv) ub mj xa ja
  exact particle_together_cancel w ne qa qb bi ja
    (particle_together_odd w kc lp two three select neg c pm ln pi' mj)

#print axioms particle_together_minus
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
