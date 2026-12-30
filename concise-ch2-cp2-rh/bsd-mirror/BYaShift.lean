import BXzReturn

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

/-- Keep the prescribed residue while adding every prime of the support
    that is missing from the modulus. -/
theorem bya_shift_cover (w : rw_marked Q e o f M D P)
    (hv : rc_count Q e o v) (nv : ¬ SameRow Q v o)
    (hu : rc_count Q e o u) (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) :
    ∃ d, rc_count Q e o d ∧ CongruentCount Q e o v d u ∧
      ∀ p, CountPrime Q e o p → CountDvd Q e o p t →
        CountDvd Q e o p v ∨ CountDvd Q e o p d := by
  refine count_prime_induction w ht nt (fun n =>
    ∃ d, rc_count Q e o d ∧ CongruentCount Q e o v d u ∧
      ∀ p, CountPrime Q e o p → CountDvd Q e o p n →
        CountDvd Q e o p v ∨ CountDvd Q e o p d) ?_ ?_
  · intro a ae
    exact ⟨u,hu,residue_refl w hu hv nv,fun p hp pa =>
      (bsp_avoid_unit w a p hp pa (cd_move w pa am_refl ae)).elim⟩
  rintro p a b hp ha _ ⟨d,hd,du,old⟩ pa
  obtain ⟨x,hx,xe,side⟩ : ∃ x, rc_count Q e o x ∧ CongruentCount Q e o v x e ∧
      (CountDvd Q e o p v ∨ CountDvd Q e o p x) := by
    rcases cd_decide w hp.1 hv with pv|miss
    · exact ⟨e,count_one w,residue_refl w (count_one w) hv nv,.inl pv⟩
    obtain ⟨y,hy,x,py,xe⟩ := count_inverse w hp.1 hv nv
      (fun c hc cp cv => bam_coprime w hp miss c hc cv cp)
    exact ⟨x,count_mul w hp.1 hy py,xe,.inr ⟨y,hy,py⟩⟩
  obtain ⟨z,hz,xd⟩ := cd_mul w hx hd
  refine ⟨z,hz,residue_mul w hv nv xe du xd am_one_left,?_⟩
  intro q hq qb
  rcases count_euclid w hq hp.1 ha pa qb with qp|qa
  · rcases side with pv|px
    · exact .inl (cd_trans w qp pv)
    exact .inr (cd_trans w (cd_trans w qp px) ⟨d,hd,xd⟩)
  rcases old q hq qa with qv|qd
  · exact .inl qv
  exact .inr (cd_trans w qd ⟨x,hx,aq_comm w xd (cd_axis w hd)⟩)

/-- The same shift works for every retained unit residue. The translated
    index has successor divisible by the modulus, so it misses the unit
    residue and retains every required prime exclusion. -/
theorem bya_shift (w : rw_marked Q e o f M D P)
    (hv : rc_count Q e o v) (nv : ¬ SameRow Q v o)
    (two : IntrinsicSum Q e e u) (uv : Smaller Q e o u v)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) :
    ∃ d, rc_count Q e o d ∧ ∀ i j, rc_count Q e o i → rc_count Q e o j →
      IntrinsicSum Q j d i → BSpAvoid Q e o t i → CongruentCount Q e o v i e →
      BSpAvoid Q e o t j ∧ ¬ CongruentCount Q e o v j e := by
  have hu := rc_succ (count_one w) two
  obtain ⟨d,hd,du,cover⟩ := bya_shift_cover w hv nv hu ht nt
  refine ⟨d,hd,?_⟩
  intro i j _ hj jd keep ie
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨k,je⟩ := plus j e
  obtain ⟨n,ju⟩ := plus j u
  have en := residue_trans w hv (residue_symm ie)
    (residue_add_right w hv nv du hj (an_swap w jd) (an_swap w ju))
  have vk := residue_gap_dvd w hv (rc_succ hj je) (an_swap w (defect_assoc w je two ju)) en
  constructor
  · intro p hp pj pt
    rcases cover p hp pt with pv|pd
    · obtain ⟨x,hx,px⟩ := cd_diff w hp.1 (count_one w) pj (cd_trans w pv vk) je
      exact hp.2.2.1 (factor_one w hp.1 hx px).1
    exact keep p hp (cd_add w pj pd jd) pt
  intro unit
  have ku := residue_add_right w hv nv unit (count_one w) je two
  exact fixed_small_nonmultiple w hv nv hu (ri_two_live w two) uv
    (residue_dvd_transport w hv ku vk)

#print axioms bya_shift_cover
#print axioms bya_shift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
