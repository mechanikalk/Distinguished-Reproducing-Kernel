import BYvModel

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

/-- Index i = j+1 tests the actual source sj+1 against a. -/
def BYwMark (Q : X → X → Prop) (e o s a i : X) : Prop :=
  ∃ j z m, rc_count Q e o j ∧ IntrinsicSum Q j e i ∧ am_mul Q e o s j z ∧
    IntrinsicSum Q z e m ∧ CountDvd Q e o a m

theorem byw_mark_test (w : rw_marked Q e o f M D P)
    (hs : rc_count Q e o s) (ha : rc_count Q e o a) : BFsTest Q e o (BYwMark Q e o s a) := by
  constructor
  · intro i hi ni
    obtain ⟨j,hj,ji⟩ := (rc_cases hi).resolve_left ni
    obtain ⟨z,hz,sj⟩ := cd_mul w hs hj
    obtain ⟨m,zm⟩ := (an_group w).reversible.toProbeSum.total z e
    rcases cd_decide w ha (rc_succ hz zm) with hit|miss
    · exact .inl ⟨j,z,m,hj,ji,sj,zm,hit⟩
    right
    rintro ⟨k,u,v,_,ki,sk,uv,dvd⟩
    have uz := am_congr w sk sj am_refl (rc_injective w ki ji am_refl)
    exact miss (cd_move w dvd am_refl
      ((an_group w).single ((ag_rows w uz am_refl am_refl).mp uv) zm))
  intro i n _ _ eq
  constructor
  · rintro ⟨j,z,m,hj,ji,sj,zm,dvd⟩
    exact ⟨j,z,m,hj,(ag_rows w am_refl am_refl eq).mp ji,sj,zm,dvd⟩
  rintro ⟨j,z,m,hj,jn,sj,zm,dvd⟩
  exact ⟨j,z,m,hj,(ag_rows w am_refl am_refl eq).mpr jn,sj,zm,dvd⟩

theorem byw_mark_data (w : rw_marked Q e o f M D P)
    (hs : rc_count Q e o s) (ha : rc_count Q e o a) :
    BOData Q e o (BFsKeep Q o (BYwMark Q e o s a) (BAOnes Q e)) :=
  bfs_keep w (ba_ones w) (byw_mark_test w hs ha)

/-- Two hits force a to divide their distance. The products k(sj+1)
    and j(sk+1) differ by k-j even when s and a share a factor. -/
theorem byw_mark_gap (w : rw_marked Q e o f M D P) (ha : rc_count Q e o a)
    (left : BYwMark Q e o s a i) (right : BYwMark Q e o s a n)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (gap : IntrinsicSum Q i d n) :
    Within Q e o a d := by
  obtain ⟨j,z,m,hj,ji,sj,zm,am⟩ := left
  obtain ⟨k,y,b,hk,kn,sk,yb,ab⟩ := right
  obtain ⟨c,jc⟩ := (an_group w).reversible.toProbeSum.total j d
  have jk := (ag_rows w am_refl am_refl (rc_injective w (bp_swap w ji gap jc) kn am_refl)).mp jc
  have rj := cd_axis w hj
  have rk := cd_axis w hk
  obtain ⟨t,kt,_⟩ := am_total w rk z
  have jt := aq_comm w (am_compose w (aq_comm w sk rk) sj kt) rj
  have rm := an_sum_axis w (am_closed w sj rj) (cd_axis w (count_one w)) zm
  have rb := an_sum_axis w (am_closed w sk rk) (cd_axis w (count_one w)) yb
  obtain ⟨u,km,_⟩ := am_total w rk m
  obtain ⟨v,jb,_⟩ := am_total w rj b
  have tu := ag_distrib w zm kt (am_one_right w rk) km
  have tv := ag_distrib w yb jt (am_one_right w rj) jb
  exact divisor_within w ha nd (cd_diff w ha hd
    (cd_trans w ab ⟨j,hj,aq_comm w jb rb⟩) (cd_trans w am ⟨k,hk,aq_comm w km rm⟩)
    (defect_assoc w tv jk tu))

/-- At a hit the previous count times a fits under that very index.
    Retaining this bound at every later hit also bounds each full prefix. -/
theorem byw_progression (w : rw_marked Q e o f M D P) (ha : rc_count Q e o a)
    (scan : BOScan Q e o (BFsKeep Q o (BYwMark Q e o s a) (BAOnes Q e)) o r h)
    (ah : am_mul Q e o a h x) (ra : IntrinsicSum Q r a y) : Within Q e o x y := by
  have grp := an_group w
  refine (scan (fun n v => ∀ t, am_mul Q e o a v t →
      (∀ u, IntrinsicSum Q n a u → Within Q e o t u) ∧
      ∀ i, BYwMark Q e o s a i → Smaller Q e o n i → Within Q e o t i)
    ?_ ?_ x ah).1 y ra
  · intro n v no vo t av
    have to' := (am_zero w av).mpr (.inr vo)
    constructor
    · intro u nu
      exact ⟨a,ha,(ag_rows w (am_trans to' (am_rev no)) am_refl am_refl).mpr nu⟩
    rintro i _ ⟨d,hd,_,di⟩
    exact ⟨d,hd,(ag_rows w (am_trans to' (am_rev no)) am_refl am_refl).mpr di⟩
  intro n i u v hn ih ni step t av
  obtain ⟨_,z,read,uz⟩ := step.resolve_right
    (fun miss => miss.1 (cd_zero w (rc_succ hn ni) am_refl))
  rcases read with ⟨hit,ze⟩|⟨_,zo⟩
  · have uv := (ag_rows w am_refl ze am_refl).mp uz
    obtain ⟨b,au,_⟩ := am_total w (cd_axis w ha) u
    have bt := ag_distrib w uv au (am_one_right w (cd_axis w ha)) av
    have bi := (ih b au).2 i hit ⟨e,count_one w,am_one_live w,ni⟩
    constructor
    · exact fun _ ia => bds_harmonic_add w bi (bo_inside w) bt ia
    rintro j later ⟨d,hd,nd,gap⟩
    exact bds_harmonic_add w bi (byw_mark_gap w ha hit later hd nd gap) bt gap
  have au := am_move w av am_refl (am_rev ((rc_add_zero w zo).mp uz)) am_refl
  constructor
  · intro c ic
    obtain ⟨b,nb⟩ := grp.reversible.toProbeSum.total n a
    exact within_trans w ((ih t au).1 b nb) ⟨e,count_one w,bp_swap w ni ic nb⟩
  exact fun j later ij => (ih t au).2 j later (bh_then w ⟨e,count_one w,ni⟩ ij)

#print axioms BYwMark
#print axioms byw_mark_test
#print axioms byw_mark_data
#print axioms byw_mark_gap
#print axioms byw_progression
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
