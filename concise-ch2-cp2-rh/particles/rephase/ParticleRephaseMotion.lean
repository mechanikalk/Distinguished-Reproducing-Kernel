import ParticleRephasePhase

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

/-- The two readings already resolve the pairing. Rescale them by
    inverse unit phases and compare the resolutions to obtain a
    shared motion, with no change to the mixed product. -/
theorem particle_rephase_motion (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (pair : PairResolution Q e o F' G')
    (mn : am_star Q e o m n) (unit : am_mul Q e o m n e) :
    ∃ a b U', am_star Q e o a b ∧ am_mul Q e o a b e ∧
      am_mul Q e o a a m ∧ am_mul Q e o b b n ∧
      TableAction K U' ∧ TableAction L U' ∧
      MotionGain Q e o U' F' a ∧ MotionGain Q e o U' G' b := by
  obtain ⟨a,⟨b,star,ab⟩,aa⟩ := particle_rephase_root w (m:=m) ⟨n,mn,unit⟩
  obtain ⟨A',B',scaled,fa,gb⟩ := particle_factor_scale w kc lp two three pair
    (a:=a) (b:=b) ⟨b,star,ab⟩ ⟨a,am_star_rev w star,am_reverse w ab⟩
  obtain ⟨U',ck,cl,graph,_⟩ := particle_square_motion w kc lp scaled pair
  exact ⟨a,b,U',star,ab,aa,rr_square_star w aa star mn,ck,cl,
    fun x y i j xy fi fj => fa x i j fi (((graph x y).mp xy j).1.mpr fj),
    fun x y i j xy gi gj => gb x i j gi (((graph x y).mp xy j).2.mpr gj)⟩

/-- The inverse action exchanges the two scalar gains. -/
theorem particle_rephase_reverse (w : rw_marked Q e o f M D₀ P)
    (ab : am_mul Q e o a b e) (fu : MotionGain Q e o U' F' a) :
    MotionGain Q e o (Reverse U') F' b :=
  fun x y i j xy xi yj => particle_reassociate w (am_reverse w ab)
    (fu y x j i xy yj xi) am_one_left

#print axioms particle_rephase_motion
#print axioms particle_rephase_reverse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
