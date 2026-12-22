import ParticleCyclicEdges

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

/-- Read the fitted coefficient equation at any specified output
    representative of the section. -/
theorem particle_cyclic_read (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ph : PowerSpace Q e o K r H') (hit : H' x a)
    (fit : PlaneFit Q e o H' (BlockTwo Q e o f) i j k o)
    (point : BlockTwo Q e o f x A B C o) : Blend Q e o A B C o i j k o a := by
  obtain ⟨v,hv,eval⟩ := fit x A B C o point
  exact particle_blend_weights w eval am_refl am_refl am_refl am_refl
    (particle_section_single w kc two three ph.1 hv hit)

/-- Each measured triple fixes three scaled coefficients. The sum
    without weights measures the component fixed by the two motions. -/
theorem particle_cyclic_recover (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (mn : IntrinsicSum Q m n g)
    (mm : am_mul Q e o m m n) (nn : am_mul Q e o n n m) (prod : am_mul Q e o m n e)
    (row : BlockTwo Q e o f x e e e o) (left : BlockTwo Q e o f y m e n o)
    (right : BlockTwo Q e o f z n e m o)
    (ph : PowerSpace Q e o K r H') (ha : H' x a) (hb : H' y b) (hc : H' z c)
    (ri : Aligned Q e i) (rj : Aligned Q e j) (rk : Aligned Q e k)
    (fit : PlaneFit Q e o H' (BlockTwo Q e o f) i j k o) :
    (∀ A B u v, am_mul Q e o n b A → am_mul Q e o m c B → IntrinsicSum Q A B u →
      IntrinsicSum Q a u v → am_mul Q e o t i v) ∧
    (∀ u v, IntrinsicSum Q b c u → IntrinsicSum Q a u v → am_mul Q e o t j v) ∧
    (∀ A B u v, am_mul Q e o m b A → am_mul Q e o n c B → IntrinsicSum Q A B u →
      IntrinsicSum Q a u v → am_mul Q e o t k v) := by
  have h := particle_cyclic_read w kc two three ph ha fit row
  have l := particle_cyclic_read w kc two three ph hb fit left
  have p := particle_cyclic_read w kc two three ph hc fit right
  exact ⟨fun _ _ u _ na mb ab av =>
    particle_cyclic_edges w two three neg mn mm nn prod ri rj rk h l p na mb ⟨u,ab,av⟩,
    fun _ _ => particle_cyclic_sum w two three neg mn ri rj rk h l p,
    fun _ _ u _ ma nb ab av =>
      particle_cyclic_last w two three neg mn mm nn prod ri rj rk h l p ma nb ⟨u,ab,av⟩⟩

/-- Uniqueness uses only the common probes and the nonzero count.
    There is no choice of an interpolation basis in the proof. -/
theorem particle_cyclic_unique (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (mn : IntrinsicSum Q m n g)
    (mm : am_mul Q e o m m n) (nn : am_mul Q e o n n m) (prod : am_mul Q e o m n e)
    (td : am_mul Q e o t d e)
    (row : BlockTwo Q e o f x e e e o) (left : BlockTwo Q e o f y m e n o)
    (right : BlockTwo Q e o f z n e m o) :
    ∀ H' J' a b c, PowerSpace Q e o K r H' → PowerSpace Q e o K r J' →
      H' x a → H' y b → H' z c → J' x a → J' y b → J' z c → Equivalent H' J' := by
  intro H' J' a b c ph pj ha hb hc ja jb jc
  obtain ⟨i,j,k,ri,rj,rk,fit⟩ := (particle_block_complete w kc two three ph.1).2.2.1 ph.2
  obtain ⟨I,J,N,rI,rJ,rN,other⟩ := (particle_block_complete w kc two three pj.1).2.2.1 pj.2
  obtain ⟨fi,fj,fk⟩ := particle_cyclic_recover w kc two three neg mn mm nn prod row left right
    ph ha hb hc ri rj rk fit
  obtain ⟨gi,gj,gk⟩ := particle_cyclic_recover w kc two three neg mn mm nn prod row left right
    pj ja jb jc rI rJ rN other
  have nt : ¬ SameRow Q t o := fun h => am_one_live w (am_congr w td am_zero_left h am_refl)
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨u,bc⟩ := add b c
  obtain ⟨v,av⟩ := add a u
  have middle := (am_cancel w nt (fj u v bc av) (gj u v bc av)).mpr am_refl
  have eq : ∀ m n i j, Aligned Q e m → Aligned Q e n →
      (∀ A B u v, am_mul Q e o m b A → am_mul Q e o n c B → IntrinsicSum Q A B u →
        IntrinsicSum Q a u v → am_mul Q e o t i v) →
      (∀ A B u v, am_mul Q e o m b A → am_mul Q e o n c B → IntrinsicSum Q A B u →
        IntrinsicSum Q a u v → am_mul Q e o t j v) → SameRow Q i j := by
    intro m n i j rm rn l p
    obtain ⟨A,mb,_⟩ := am_total w rm b
    obtain ⟨B,nc,_⟩ := am_total w rn c
    obtain ⟨q,ab⟩ := add A B
    obtain ⟨s,aq⟩ := add a q
    exact (am_cancel w nt (l A B q s mb nc ab aq) (p A B q s mb nc ab aq)).mpr am_refl
  have rm := ad_axis w mm
  have rn := ad_axis w nn
  exact particle_fit_same w kc two three _ (particle_block_two w two).1 ph.1 pj.1 fit other
    ⟨eq n m i I rn rm fi gi,middle,eq m n k N rm rn fk gk,am_refl⟩

#print axioms particle_cyclic_read
#print axioms particle_cyclic_recover
#print axioms particle_cyclic_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
