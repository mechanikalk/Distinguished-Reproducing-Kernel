import ParticlePrimitiveRead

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

/-- Observations exist everywhere and are insensitive to names of
    the output row. No linearity, uniqueness or span condition. -/
def OutputRows (Q F' : X → X → Prop) : Prop :=
  (∀ x, ∃ a, F' x a) ∧ ∀ x a b, F' x a → SameRow Q a b → F' x b

/-- Does adding two scalar comparisons recover the whole pairing?
    Test all outputs of both tables. No choice of frame is involved. -/
def PairResolution (Q : X → X → Prop) (e o : X) (F' G' : X → X → Prop) : Prop :=
  OutputRows Q F' ∧ OutputRows Q G' ∧
  ∀ x y a b c d, F' x a → G' x b → F' y c → G' y d →
    ∃ i j p q z, am_star Q e o c i ∧ am_star Q e o d j ∧
      am_mul Q e o a i p ∧ am_mul Q e o b j q ∧ IntrinsicSum Q p q z ∧ ap_value Q e o x y z

theorem particle_frame_coeff (w : rw_marked Q e o f M D₀ P) (basis : PlaneFrame Q e o e i j)
    (sum : FrameSum Q e o i j a b x) :
    ap_value Q e o x i a ∧ ap_value Q e o x j b := by
  obtain ⟨p,q,ai,bj,pq⟩ := sum
  exact frame_sum_read w basis ⟨p,q,ai,bj,pq⟩
    (am_one_right w (ad_axis w ai)) (am_one_right w (ad_axis w bj))

/-- Recover the two coefficients directly by evaluation. -/
theorem particle_frame_restore (w : rw_marked Q e o f M D₀ P) (basis : PlaneFrame Q e o e i j)
    (xi : ap_value Q e o x i a) (xj : ap_value Q e o x j b) :
    FrameSum Q e o i j a b x := by
  obtain ⟨c,d,exp⟩ := frame_expansion w basis x
  have obs := particle_frame_coeff w basis exp
  obtain ⟨p,q,ci,dj,pq⟩ := exp
  exact ⟨p,q,am_move w ci (ap_unique w obs.1 xi) am_refl am_refl,
    am_move w dj (ap_unique w obs.2 xj) am_refl am_refl,pq⟩

theorem particle_frame_comparison (w : rw_marked Q e o f M D₀ P) (basis : PlaneFrame Q e o e i j)
    (first : FrameSum Q e o i j a b x) (second : FrameSum Q e o i j c d y)
    (cu : am_star Q e o c u) (dv : am_star Q e o d v)
    (au : am_mul Q e o a u p) (bv : am_mul Q e o b v q)
    (pq : IntrinsicSum Q p q z) : ap_value Q e o x y z := by
  obtain ⟨xi,xj⟩ := particle_frame_coeff w basis first
  obtain ⟨_,_,ci,dj,sum⟩ := second
  exact ah_add_right w (ah_right w xi cu ci au) (ah_right w xj dv dj bv) sum pq

theorem particle_frame_resolves (w : rw_marked Q e o f M D₀ P)
    (source : ∃ u v, PlaneFrame Q e o e u v ∧
      (∀ x a, F' x a ↔ ap_value Q e o x u a) ∧ (∀ x a, G' x a ↔ ap_value Q e o x v a)) :
    PairResolution Q e o F' G' := by
  obtain ⟨u,v,basis,first,second⟩ := source
  have rows : ∀ F' u, (∀ x a, F' x a ↔ ap_value Q e o x u a) → OutputRows Q F' := by
    intro F' u label
    constructor
    · intro x
      obtain ⟨a,xu,_⟩ := ap_total w x u
      exact ⟨a,(label x a).mpr xu⟩
    intro x a b fa ab
    exact (label x b).mpr (ap_compat w ((label x a).mp fa) am_refl am_refl ab)
  refine ⟨rows _ _ first,rows _ _ second,?_⟩
  intro x y a b c d fa gb fc gd
  have xu := (first x a).mp fa
  have xv := (second x b).mp gb
  have yu := (first y c).mp fc
  have yv := (second y d).mp gd
  obtain ⟨i,_,ci,_⟩ := am_star_total w yu.1
  obtain ⟨j,_,dj,_⟩ := am_star_total w yv.1
  obtain ⟨p,ai,_⟩ := am_total w xu.1 i
  obtain ⟨q,bj,_⟩ := am_total w xv.1 j
  obtain ⟨z,pq⟩ := (an_group w).reversible.toProbeSum.total p q
  exact ⟨i,j,p,q,z,ci,dj,ai,bj,pq,particle_frame_comparison w basis
    (particle_frame_restore w basis xu xv) (particle_frame_restore w basis yu yv) ci dj ai bj pq⟩

#print axioms OutputRows
#print axioms PairResolution
#print axioms particle_frame_coeff
#print axioms particle_frame_restore
#print axioms particle_frame_comparison
#print axioms particle_frame_resolves
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
