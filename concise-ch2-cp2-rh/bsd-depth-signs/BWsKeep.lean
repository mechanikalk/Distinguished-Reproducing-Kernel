import BWsKeep1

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

/-- Among prime factors of a given count, add just those with
    no negative power in the prefix. Repeated factors give the
    same restriction. All other prime directions remain unchanged. -/
theorem bws_keep_factors (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hn : rc_count Q e o n) (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) :
    ∃ u, rc_count Q e o u ∧ ¬ SameRow Q u o ∧ CountDvd Q e o t u ∧
      ∀ p, CountPrime Q e o p → (¬ CountDvd Q e o p u ↔
        ¬ CountDvd Q e o p t ∧ (CountDvd Q e o p m → BWsSeen Q e o G n p)) := by
  refine count_prime_induction w hm nm (fun m =>
    ∃ u, rc_count Q e o u ∧ ¬ SameRow Q u o ∧ CountDvd Q e o t u ∧
      ∀ p, CountPrime Q e o p → (¬ CountDvd Q e o p u ↔
        ¬ CountDvd Q e o p t ∧ (CountDvd Q e o p m → BWsSeen Q e o G n p))) ?_ ?_
  · intro a ae
    refine ⟨t,ht,nt,cd_self w ht,?_⟩
    intro p hp
    refine ⟨fun miss => ⟨miss,?_⟩,fun hit => hit.1⟩
    intro pa
    obtain ⟨b,hb,pb⟩ := cd_move w pa am_refl ae
    exact (hp.2.2.1 (factor_one w hp.1 hb pb).1).elim
  rintro p a b hp ha _ ⟨u,hu,nu,tu,old⟩ pa
  have ab : CountDvd Q e o a b := ⟨p,hp.1,aq_comm w pa (cd_axis w ha)⟩
  rcases bws_seen_cases w data hp hn with yes|no
  · refine ⟨u,hu,nu,tu,?_⟩
    intro q hq
    constructor
    · intro qu
      obtain ⟨qt,prev⟩ := (old q hq).mp qu
      refine ⟨qt,?_⟩
      intro qb
      rcases count_euclid w hq hp.1 ha pa qb with qp|qa
      · exact bws_seen_move w (am_rev (bhc_prime w hq hp qp)) yes
      exact prev qa
    rintro ⟨qt,seen⟩
    exact (old q hq).mpr ⟨qt,fun qa => seen (cd_trans w qa ab)⟩
  obtain ⟨v,hv,pu⟩ := cd_mul w hp.1 hu
  have uv : CountDvd Q e o u v := ⟨p,hp.1,aq_comm w pu (cd_axis w hu)⟩
  refine ⟨v,hv,aq_live w pu hp.2.1 nu,cd_trans w tu uv,?_⟩
  intro q hq
  constructor
  · intro qv
    obtain ⟨qt,prev⟩ := (old q hq).mp (fun qu => qv (cd_trans w qu uv))
    refine ⟨qt,?_⟩
    intro qb
    exact prev ((count_euclid w hq hp.1 ha pa qb).resolve_left
      (fun qp => qv (cd_trans w qp ⟨u,hu,pu⟩)))
  rintro ⟨qt,seen⟩ qv
  rcases count_euclid w hq hp.1 hu pu qv with qp|qu
  · exact no (bws_seen_move w (bhc_prime w hq hp qp) (seen (cd_trans w qp ⟨a,ha,pa⟩)))
  exact (old q hq).mpr ⟨qt,fun qa => seen (cd_trans w qa ab)⟩ qu

/-- One multiple of the old exception count keeps precisely the
    surviving columns with a negative reading through n. -/
theorem bws_keep (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hn : rc_count Q e o n) :
    ∃ u, rc_count Q e o u ∧ ¬ SameRow Q u o ∧ CountDvd Q e o t u ∧
      ∀ p, CountPrime Q e o p → Within Q e o p n →
        (¬ CountDvd Q e o p u ↔ ¬ CountDvd Q e o p t ∧ BWsSeen Q e o G n p) := by
  obtain ⟨m,hm,nm,all⟩ := count_common_multiple w hn
  obtain ⟨u,hu,nu,tu,rule⟩ := bws_keep_factors w data ht nt hn hm nm
  refine ⟨u,hu,nu,tu,?_⟩
  intro p hp pn
  constructor
  · intro miss
    obtain ⟨pt,seen⟩ := (rule p hp).mp miss
    exact ⟨pt,seen (all p hp.1 hp.2.1 pn)⟩
  rintro ⟨pt,seen⟩
  exact (rule p hp).mpr ⟨pt,fun _ => seen⟩

#print axioms bws_keep_factors
#print axioms bws_keep
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
