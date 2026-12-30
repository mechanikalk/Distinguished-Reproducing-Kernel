import BLPassCell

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop}

/-- Scanning for divisors beyond their target adds no new hit. -/
theorem bl_pass_tail (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hq : rc_count Q e o q) (nq : ¬ SameRow Q q o) (qn : Within Q e o q n)
    (read : BODiv Q e o F q u) (scan : BOScan Q e o F q n v) : SameRow Q u v := by
  refine (scan (fun a b => BOScan Q e o F q a b ∧
    (Within Q e o q a → SameRow Q u b)) ?_ ?_).2 qn
  · intro x y xo yo
    refine ⟨bo_start xo yo,?_⟩
    rintro ⟨b,hb,qb⟩
    exact (nq (ro_proper w (roc_nonnegative w hq) (roc_nonnegative w hb)
      ((ag_rows w am_refl am_refl xo).mp qb)).1).elim
  intro i x r t hi ih ix step
  have now := bo_next hi ih.1 ix step
  refine ⟨now,?_⟩
  intro qx
  rcases hs_row_cases w q x with eq|ne
  · exact bo_prefix w am_refl (fun a b s z ha na _ => data.2.2 a b s z ha na)
      read now eq
  rcases step with ⟨hit,_⟩|⟨_,rt⟩
  · exact (ne (count_bound_antisymm w qx (divisor_within w (rc_succ hi ix) nq hit))).elim
  exact am_trans (ih.2 (bqh_back w ix qx ne)) rt

/-- At a spacing m dividing n, write m q = n. The product test on
    a row is just the divisor test at q. The same weight multiplies
    each contribution to its running sum. -/
theorem bl_pass_scan (w : rw_marked Q e o f M D P) (coeff : BOData Q e o G)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) (mq : am_mul Q e o m q n)
    (ma : G m a)
    (cells : ∀ d v, rc_count Q e o d → ¬ SameRow Q d o → H d v → BLPassCell Q e o F G n m d v)
    (scan : BOScan Q e o H o x v) : ∃ b, BOScan Q e o F q x b ∧ am_mul Q e o a b v := by
  have ra := am_star_axis w (whole_real w (coeff.2.1 m a hm nm ma))
  refine scan (fun i t => ∃ b, BOScan Q e o F q i b ∧ am_mul Q e o a b t) ?_ ?_
  · exact fun _ _ io to' => ⟨o,bo_start io am_refl,
      am_move w (am_zero_right w ra) am_refl am_refl (am_rev to')⟩
  rintro i d j t hi ⟨b,prev,ab⟩ id' step
  have hd := rc_succ hi id'
  obtain ⟨_,z,dz,jz⟩ := step.resolve_right (fun no => no.1 (cd_zero w hd am_refl))
  obtain ⟨k,md,hit⟩ := cells d z hd (roc_live w hi id') dz
  rcases hit with ⟨yes,c,y,mc,dy,cy⟩|⟨miss,zo⟩
  · have dq := bhc_unscale w nm hd md mq yes
    have ay := am_move w cy (coeff.2.2 m m c a hm nm am_refl mc ma) am_refl am_refl
    obtain ⟨s,by'⟩ := (an_group w).reversible.toProbeSum.total b y
    obtain ⟨p,ap,_⟩ := am_total w ra s
    exact ⟨s,bo_next hi prev id' (.inl ⟨dq,y,dy,by'⟩),
      am_move w ap am_refl am_refl ((an_group w).single (ag_distrib w by' ab ay ap) jz)⟩
  have no : ¬ CountDvd Q e o d q := by
    rintro ⟨c,hc,dc⟩
    exact miss ⟨c,hc,am_compose w md dc mq⟩
  exact ⟨b,bo_next hi prev id' (.inr ⟨no,am_refl⟩),
    am_move w ab am_refl am_refl ((rc_add_zero w zo).mp jz)⟩

theorem bl_pass_row (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (coeff : BOData Q e o G) (nn : ¬ SameRow Q n o)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (cells : ∀ d v, rc_count Q e o d → ¬ SameRow Q d o → H d v → BLPassCell Q e o F G n m d v)
    (scan : BOScan Q e o H o n u) (term : BLTerm Q e o (BODiv Q e o F) G m n v) :
    SameRow Q u v := by
  obtain ⟨a,b,ma,atB,ab⟩ := term
  rcases atB with ⟨q,hq,mq,read⟩|⟨miss,bo⟩
  · obtain ⟨c,line,ac⟩ := bl_pass_scan w coeff hm nm mq ma cells scan
    have qn := divisor_within w hq nn ⟨m,hm,aq_comm w mq (cd_axis w hq)⟩
    have nq := fun qo => nn ((am_zero w mq).mpr (.inr qo))
    exact am_congr w ac ab am_refl (am_rev (bl_pass_tail w data hq nq qn read line))
  refine am_trans (bk_zero w ?_ scan) (am_rev ((am_zero w ab).mpr (.inr bo)))
  intro d t hd nd h
  obtain ⟨_,md,hit⟩ := cells d t hd nd h
  rcases hit with ⟨yes,_⟩|⟨_,to'⟩
  · exact (miss (cd_trans w ⟨d,hd,md⟩ yes)).elim
  exact to'

#print axioms bl_pass_tail
#print axioms bl_pass_scan
#print axioms bl_pass_row
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
