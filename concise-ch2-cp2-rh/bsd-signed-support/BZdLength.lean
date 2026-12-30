import BZdLarge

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

variable {a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ x₂ y₂ z₂ : X}
variable {F₄ G₄ H₄ : X → X → X → X → X → Prop}

variable {F₅ G₅ : X → X → X → X → X → X → Prop}

variable {C' D' t₁ s₁ i₁ j₁ u₁ v₁ : X}
variable {P₄ R₄ S₄ T₄ U₄ V₄ : X → X → X → X → X → Prop}

/-- For a multiplier all of whose prime divisors are at most n, the
    recovered length bounds its size by the corresponding power of n. -/
theorem bzd_cap (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (hi : rc_count Q e o i)
    (len : CountLength Q e o t i)
    (all : ∀ p, CountPrime Q e o p → CountDvd Q e o p t → Within Q e o p n) :
    ∃ z, rpow_at Q e o n i z ∧ Within Q e o t z := by
  refine rc_induct hi (fun j => ∀ a, CountLength Q e o a j →
    (∀ p, CountPrime Q e o p → CountDvd Q e o p a → Within Q e o p n) →
      ∃ z, rpow_at Q e o n j z ∧ Within Q e o a z) ?_ ?_ t len all
  · intro j jo a la _
    exact ⟨e,(rpow_zero_iff w (cd_axis w hn) jo).mpr am_refl,
      o,rc_null am_refl,(rc_add_zero w am_refl).mpr (bzb_length_zero w jo la)⟩
  intro j l hj old jl a la each
  obtain ⟨p,b,hp,lb,pb⟩ := bzb_peel w hj jl la
  have hb := (tally_input w lb).1
  have pn := each p hp ⟨b,hb,pb⟩
  have ba : CountDvd Q e o b a := ⟨p,hp.1,aq_comm w pb (cd_axis w hb)⟩
  obtain ⟨u,nu,bu⟩ := old b lb (fun q hq qb => each q hq (cd_trans w qb ba))
  obtain ⟨v,_,nv⟩ := cd_mul w hn hb
  obtain ⟨z,_,nz⟩ := cd_mul w hn (bmo_count w hn nu)
  exact ⟨z,rpow_succ nu jl nz,within_trans w
    (be_mono w hb pn (aq_comm w pb (cd_axis w hb)) (aq_comm w nv (cd_axis w hb)))
    (be_mono w hn bu nv nz)⟩

/-- No prime repeats in t by bzd_needed, so this counts distinct
    new prime directions, beyond those already present in n. -/
theorem bzd_length (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (hk : rc_count Q e o k)
    (first : BZdFirst Q e o n j d t u y l H)
    (power : rpow_at Q e o n k v) (high : Smaller Q e o v t) :
    ∃ i, CountLength Q e o t i ∧ Smaller Q e o k i := by
  obtain ⟨i,len⟩ := tally_exists w (length_weight w) first.1 first.2.1
  have hi := tally_output w (length_weight w) len
  have all : ∀ p, CountPrime Q e o p → CountDvd Q e o p t → Within Q e o p n := by
    rintro p hp ⟨a,ha,pa⟩
    obtain ⟨z,_,nz⟩ := cd_mul w hn ha
    exact (bzd_needed w hn first hp ha pa nz).1
  obtain ⟨z,nz,tz⟩ := bzd_cap w hn hi len all
  refine ⟨i,len,(bds_bound w (.inl hi) hk).resolve_right ?_⟩
  rintro ⟨a,ha,ia⟩
  obtain ⟨b,nb,hb⟩ := bmo_pow w hn ha
  have hz := bmo_count w hn nz
  obtain ⟨r,_,zb⟩ := cd_mul w hz hb
  have rv := rpow_unique w (rpow_add w nz nb ia zb) power
  have zv := be_mono w hz (be_pos w hb (bmo_live w nn nb))
    (am_one_right w (cd_axis w hz)) (am_move w zb am_refl am_refl rv)
  exact read_no_back w high (within_trans w tz zv)

#print axioms bzd_cap
#print axioms bzd_length
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
