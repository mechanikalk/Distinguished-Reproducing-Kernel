import ParticleFactorRealize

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

/-- Agreement of the two gains forces agreement of the entire graph. -/
theorem particle_factor_unique (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (pair : PairResolution Q e o F' G') (ck : TableAction K R') (dk : TableAction K S')
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (fs : MotionGain Q e o S' F' c) (gs : MotionGain Q e o S' G' d)
    (ac : SameRow Q a c) (bd : SameRow Q b d) :
    Equivalent R' S' := by
  obtain ⟨u,v,basis,first,second⟩ := (particle_resolution_labels w kc lp).mp pair
  have same : ∀ x y z, R' x y → S' x z → SameRow (KernelEdges K) y z := by
    intro x y z xy xz
    obtain ⟨i,fi⟩ := pair.1.1 x
    obtain ⟨j,gj⟩ := pair.2.1.1 x
    obtain ⟨l,fl⟩ := pair.1.1 y
    obtain ⟨m,gm⟩ := pair.2.1.1 y
    obtain ⟨n,fn⟩ := pair.1.1 z
    obtain ⟨p,gp⟩ := pair.2.1.1 z
    have ln := am_congr w (fr x y i l xy fi fl) (fs x z i n xz fi fn) ac am_refl
    have mp := am_congr w (gr x y j m xy gj gm) (gs x z j p xz gj gp) bd am_refl
    exact (hs_point_rows w kc lp y z).2.mp (frame_separates w basis
      (ap_compat w ((first y l).mp fl) am_refl am_refl ln) ((first z n).mp fn)
      (ap_compat w ((second y m).mp gm) am_refl am_refl mp) ((second z p).mp gp))
  intro x y
  constructor
  · intro xy
    obtain ⟨z,xz⟩ := dk.total x
    exact dk.respects am_refl (am_rev (same x y z xy xz)) xz
  intro xy
  obtain ⟨z,xz⟩ := ck.total x
  exact ck.respects am_refl (same x z y xz xy) xz

theorem particle_factor_apart (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (pair : PairResolution Q e o F' G') (ph : SixthPair Q e o a b)
    (ck : TableAction K R')
    (fr : MotionGain Q e o R' F' a) (fs : MotionGain Q e o S' F' b) :
    ¬ Equivalent R' S' := by
  intro same
  obtain ⟨u,_,frame,first,_⟩ := (particle_resolution_labels w kc lp).mp pair
  obtain ⟨y,uy⟩ := ck.total u
  obtain ⟨i,fi⟩ := pair.1.1 y
  have fe := (first u e).mpr frame.2.1
  have ai := fr u y e i uy fe fi
  have bi := fs u y e i ((same u y).mp uy) fe fi
  have ae := am_one_right w (ad_axis w ph.2.2)
  have be := am_one_right w ph.1
  exact (particle_factor_six w ph).2.2.2.1
    (am_trans (am_congr w ae ai am_refl am_refl) (am_congr w bi be am_refl am_refl))

#print axioms particle_factor_unique
#print axioms particle_factor_apart
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
