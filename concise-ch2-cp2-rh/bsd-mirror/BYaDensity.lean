import BYaDensityStep

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- At every endpoint the retained fraction of the cleared harmonic
    sum is at least the surviving fraction of a full period of s.
    Repeated primes extend the period without removing an entry. -/
theorem bya_density (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o)
    (hl : rc_count Q e o l) (data : BOData Q e o F)
    (pos : ∀ i y, rc_count Q e o i → ¬ SameRow Q i o → F i y → rc_count Q e o y)
    (rule : ∀ i y, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o i n →
      F i y → am_mul Q e o i y l)
    (base : BOScan Q e o (BSpRough Q e o t F) o n x)
    (cut : BOScan Q e o (BSpRough Q e o s (BSpRough Q e o t F)) o n y)
    (period : BOScan Q e o (BSpRough Q e o s (BAOnes Q e)) o s m)
    (mx : am_mul Q e o m x a) (sy : am_mul Q e o s y b) : Within Q e o a b := by
  have raw := bsp_rough_data w data ht nt
  have hn := base (fun i _ => rc_count Q e o i) (fun _ _ io _ => rc_null io)
    (fun _ _ _ _ hi _ step _ => rc_succ hi step)
  refine count_prime_induction w hs ns (fun s => ∀ y m a b,
    BOScan Q e o (BSpRough Q e o s (BSpRough Q e o t F)) o n y →
    BOScan Q e o (BSpRough Q e o s (BAOnes Q e)) o s m →
    am_mul Q e o m x a → am_mul Q e o s y b → Within Q e o a b)
    ?_ ?_ y m a b cut period mx sy
  · intro i ie y m a b scan units mx iy
    have hi := count_move w (count_one w) (am_rev ie)
    have me := bge_scan_one w hi (fun io => am_one_live w (am_trans (am_rev ie) io)) units ie
    have yx : SameRow Q y x := by
      refine bo_forward w raw ?_ scan base
      rintro j u v hj nj (⟨no,_⟩|⟨_,ju⟩) jv
      · exact (no (fun p hp pj pi' => bsp_avoid_unit w j p hp pj (cd_move w pi' am_refl ie))).elim
      exact raw.2.2 j j u v hj nj am_refl ju jv
    have ab := am_congr w mx iy (am_trans me (am_rev ie)) (am_rev yx)
    exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr ab⟩
  intro p i s hp hi ni ih pi' y m a b scan units mx sy
  have old := bsp_rough_data w raw hi ni
  obtain ⟨z,prior⟩ := bo_exists w old (rc_null am_refl) hn
  obtain ⟨u,prev⟩ := bo_exists w (bsp_rough_data w (ba_ones w) hi ni) (rc_null am_refl) hi
  have rate := bop_density w hp hi ni pi' prev units
  obtain ⟨c,ux,_⟩ := am_total w (cd_axis w (bmo_hits w prev).1) x
  obtain ⟨d,iz,_⟩ := am_total w (cd_axis w hi) z
  have low := ih z u c d prior prev ux iz
  rcases cd_decide w hp.1 hi with hit|miss
  · have yz := bo_forward w old (bsp_rough_dup w raw hp hi pi' hit) scan prior
    have iy := am_move w iz am_refl (am_rev yz) am_refl
    exact be_mono w hp.1 low (bhc_assoc w (rate.1 hit) ux mx) (bhc_assoc w pi' iy sy)
  obtain ⟨r,hr,rp⟩ := (rc_cases hp.1).resolve_left hp.2.1
  obtain ⟨k,rd,_⟩ := am_total w (cd_axis w hr) d
  obtain ⟨q,rz,_⟩ := am_total w (cd_axis w hr) z
  obtain ⟨v,py,_⟩ := am_total w (cd_axis w hp.1) y
  have qv := bya_density_step w ht nt hi ni hp pi' rp hl data pos rule prior scan rz py
  exact within_trans w (be_mono w hr low (bhc_assoc w (rate.2 miss r rp) ux mx) rd)
    (be_mono w hi qv (packet_commute w rz iz rd)
      (bhc_assoc w (aq_comm w pi' (cd_axis w hi)) py sy))

#print axioms bya_density
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
