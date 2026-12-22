import ParticleTurnsReturn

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

theorem particle_rephase_corner (w : rw_marked Q e o f M D₀ P)
    (fr : MotionGain Q e o R' F' a) (fu : MotionGain Q e o U' F' c)
    (xy : R' x y) (xz : U' x z) (yu : U' y u) (zv : R' z v)
    (xi : F' x i) (yj : F' y j) (zk : F' z k) (ul : F' u l) (vp : F' v p) :
    SameRow Q l p := by
  have ai := fr x y i j xy xi yj
  have ci := fu x z i k xz xi zk
  have cj := fu y u j l yu yj ul
  exact am_congr w (raq_cross w ci ai cj) (fr z v k p zv zk vp) am_refl am_refl

/-- The complementary motion and the change of phases commute on
    rows because both act by scalar gains on the same two readings. -/
theorem particle_rephase_commute (w : rw_marked Q e o f M D₀ P)
    (pair : PairResolution Q e o F' G')
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (fu : MotionGain Q e o U' F' c) (gu : MotionGain Q e o U' G' d)
    (xy : R' x y) (xz : U' x z) (yu : U' y u) (zv : R' z v) :
    SameRow Q u v := by
  obtain ⟨_,xi⟩ := pair.1.1 x
  obtain ⟨_,yj⟩ := pair.1.1 y
  obtain ⟨_,zk⟩ := pair.1.1 z
  obtain ⟨_,ul⟩ := pair.1.1 u
  obtain ⟨_,vp⟩ := pair.1.1 v
  obtain ⟨_,xi'⟩ := pair.2.1.1 x
  obtain ⟨_,yj'⟩ := pair.2.1.1 y
  obtain ⟨_,zk'⟩ := pair.2.1.1 z
  obtain ⟨_,ul'⟩ := pair.2.1.1 u
  obtain ⟨_,vp'⟩ := pair.2.1.1 v
  have eq := particle_rephase_corner w fr fu xy xz yu zv xi yj zk ul vp
  have eq' := particle_rephase_corner w gr gu xy xz yu zv xi' yj' zk' ul' vp'
  exact frame_separates w (particle_primitive_basis w)
    (ap_compat w ((first u _).mp ul) am_refl am_refl eq) ((first v _).mp vp)
    (ap_compat w ((second u _).mp ul') am_refl am_refl eq') ((second v _).mp vp')

theorem particle_rephase_neighbor (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (pair : PairResolution Q e o F' G')
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (fu : MotionGain Q e o U' F' c) (gu : MotionGain Q e o U' G' d)
    (kr : TableAction K R') (ku : TableAction K U')
    (ph : PowerSpace Q e o K r H')
    (ah : SectionMove U' A' H') (bi : SectionMove U' B' I')
    (ih : SectionMove R' I' H') :
    SectionMove R' B' A' := by
  intro x y xy l
  obtain ⟨z,xz⟩ := ku.total x
  obtain ⟨u,yu⟩ := ku.total y
  obtain ⟨v,zv⟩ := kr.total z
  have uv := particle_rephase_commute w pair first second fr gr fu gu xy xz yu zv
  have eq : H' v l ↔ H' u l :=
    ⟨fun hit => particle_partner_input w kc ph.1 hit (am_rev uv),
      fun hit => particle_partner_input w kc ph.1 hit uv⟩
  exact (bi xz l).trans ((ih zv l).trans (eq.trans (ah yu l).symm))

#print axioms particle_rephase_corner
#print axioms particle_rephase_commute
#print axioms particle_rephase_neighbor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
