import BEnReturn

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
variable {E₀ : X → Prop}

/-- All rows past a positive divisor endpoint miss its test. -/
theorem bpf_pad (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) (mn : Within Q e o m n)
    (read : BODiv Q e o F m x) (scan : BOScan Q e o F m n u) : SameRow Q x u := by
  refine (scan (fun i a => BOScan Q e o F m i a ∧
    (Within Q e o m i → SameRow Q x a)) ?_ ?_).2 mn
  · intro i a io ao
    refine ⟨bo_start io ao,?_⟩
    rintro ⟨d,hd,md⟩
    exact (nm (ro_proper w (roc_nonnegative w hm) (roc_nonnegative w hd)
      ((ag_rows w am_refl am_refl io).mp md)).1).elim
  intro i j a b hi prev ij step
  have now := bo_next hi prev.1 ij step
  refine ⟨now,?_⟩
  intro mj
  rcases hs_row_cases w m j with eq|ne
  · exact bo_prefix w am_refl (fun s t u v hs ns _ => data.2.2 s t u v hs ns) read now eq
  have ab := (step.resolve_left (fun hit => ne (count_bound_antisymm w mj
    (divisor_within w (rc_succ hi ij) nm hit.1)))).2
  exact am_trans (prev.2 (bqh_back w ij mj ne)) ab

/-- Compare the two divisor scans in the same order. Only the first visit
    to a new eligible prime changes the difference, by exactly one. -/
theorem bpf_scan (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hm : rc_count Q e o m) (mn : CountDvd Q e o m n)
    (pn : CountDvd Q e o p n)
    (only : ∀ j, CountPrime Q e o j → CountDvd Q e o j n →
      ¬ CountDvd Q e o j m → SameRow Q p j)
    (scan : BOScan Q e o (BPgUnit Q e o t) n k y) :
    ∃ x, BOScan Q e o (BPgUnit Q e o t) m k x ∧
      ((¬ CountDvd Q e o p t ∧ ¬ CountDvd Q e o p m ∧ Within Q e o p k) →
        IntrinsicSum Q x e y) ∧
      (¬ (¬ CountDvd Q e o p t ∧ ¬ CountDvd Q e o p m ∧ Within Q e o p k) →
        SameRow Q x y) := by
  let active := fun i => ¬ CountDvd Q e o p t ∧ ¬ CountDvd Q e o p m ∧ Within Q e o p i
  refine scan (fun i v => ∃ a, BOScan Q e o (BPgUnit Q e o t) m i a ∧
    (active i → IntrinsicSum Q a e v) ∧ (¬ active i → SameRow Q a v)) ?_ ?_
  · intro i v io vo
    refine ⟨v,bo_start io vo,?_,fun _ => am_refl⟩
    rintro ⟨_,_,d,hd,pd⟩
    exact (hp.2.1 (ro_proper w (roc_nonnegative w hp.1) (roc_nonnegative w hd)
      ((ag_rows w am_refl am_refl io).mp pd)).1).elim
  rintro i j u v hi ⟨a,old,gain,flat⟩ ij step
  have hj := rc_succ hi ij
  have up : active i → active j := fun h =>
    ⟨h.1,h.2.1,within_trans w h.2.2 ⟨e,count_one w,ij⟩⟩
  rcases cd_decide w hj hm with jm|miss
  · obtain ⟨_,r,entry,ur⟩ := step.resolve_right (fun no => no.1 (cd_trans w jm mn))
    obtain ⟨b,ar⟩ := (an_group w).reversible.toProbeSum.total a r
    refine ⟨b,bo_next hi old ij (.inl ⟨jm,r,entry,ar⟩),?_,?_⟩
    · intro h
      have ne := fun pj : SameRow Q p j => h.2.1 (cd_move w jm (am_rev pj) am_refl)
      exact bp_swap w (gain ⟨h.1,h.2.1,bqh_back w ij h.2.2 ne⟩) ur ar
    intro no
    exact (an_group w).single
      ((ag_rows w (flat (fun h => no (up h))) am_refl am_refl).mp ar) ur
  refine ⟨a,bo_next hi old ij (.inr ⟨miss,am_refl⟩),?_⟩
  have quiet : SameRow Q u v → (active j → ¬ SameRow Q p j) →
      (active j → IntrinsicSum Q a e v) ∧ (¬ active j → SameRow Q a v) :=
    fun uv ne => ⟨fun h => (ag_rows w am_refl am_refl uv).mp
      (gain ⟨h.1,h.2.1,bqh_back w ij h.2.2 (ne h)⟩),
      fun no => am_trans (flat (fun h => no (up h))) uv⟩
  rcases step with ⟨jn,r,⟨hit,re⟩|⟨no,ro⟩,ur⟩|⟨no,uv⟩
  · have pj := only j hit.1 jn miss
    have yes : active j := ⟨fun pt => hit.2 (cd_move w pt pj am_refl),
      fun pm => miss (cd_move w pm pj am_refl),o,rc_null am_refl,(rc_add_zero w am_refl).mpr pj⟩
    have off : ¬ active i := by
      rintro ⟨_,_,d,hd,pd⟩
      exact read_no_back w ⟨e,count_one w,am_one_live w,ij⟩
        ⟨d,hd,(ag_rows w pj am_refl am_refl).mp pd⟩
    exact ⟨fun _ => (ag_rows w (am_rev (flat off)) re am_refl).mp ur,fun bad => (bad yes).elim⟩
  · exact quiet ((rc_add_zero w ro).mp ur) (fun h pj =>
      no ⟨bpg_move w hp pj,fun jt => h.1 (cd_move w jt (am_rev pj) am_refl)⟩)
  exact quiet uv (fun _ pj => no (cd_move w pn pj am_refl))

#print axioms bpf_pad
#print axioms bpf_scan
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
