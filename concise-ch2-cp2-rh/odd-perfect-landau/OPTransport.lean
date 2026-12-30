import OPPrimeOrder

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

variable {T U : X → Prop}

/-- At a prescribed hit x, locate the prefix immediately before it. Its
    sum plus x lies within the final sum, even if later visits miss. -/
theorem op_before (w : rw_marked Q e o f M D P) (read : CountRead Q e o T m c s)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
    (hit : ∀ y, SameRow Q x y → T y) (xm : Within Q e o x m) :
    ∃ a j u v, CountRead Q e o T a j u ∧ IntrinsicSum Q a e x ∧
      IntrinsicSum Q u x v ∧ Within Q e o v s := by
  refine (read (fun b k t => CountRead Q e o T b k t ∧
    (Within Q e o x b → ∃ a j u v, CountRead Q e o T a j u ∧ IntrinsicSum Q a e x ∧
      IntrinsicSum Q u x v ∧ Within Q e o v t)) ?_ ?_).2 xm
  · intro a j u ao jo uo
    refine ⟨count_read_start ao jo uo,?_⟩
    rintro ⟨d,hd,xd⟩
    exact (nx (ro_proper w (roc_nonnegative w hx) (roc_nonnegative w hd)
      ((ag_rows w am_refl am_refl ao).mp xd)).1).elim
  rintro a b j u k v ha ⟨old,ih⟩ ab step
  refine ⟨count_read_next ha old ab step,?_⟩
  intro xb
  rcases odd_upper w ab xb with xa|same
  · obtain ⟨r,l,y,z,prefix',rx,yx,zu⟩ := ih xa
    have uv : Within Q e o u v := by
      rcases step with ⟨_,_,ub⟩|⟨_,_,eq⟩
      · exact ⟨b,rc_succ ha ab,ub⟩
      exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr eq⟩
    exact ⟨r,l,y,z,prefix',rx,yx,within_trans w zu uv⟩
  obtain ⟨_,_,ub⟩ := step.resolve_right (fun h => h.1 (hit b same))
  exact ⟨a,j,u,v,old,(ag_rows w am_refl am_refl (am_rev same)).mp ab,
    (ag_rows w am_refl (am_rev same) am_refl).mp ub,
    o,rc_null am_refl,((an_group w).reversible.toProbeSum.zero (ra_origin w) v).2⟩

/-- If multiplying each hit by p gives a hit in a second scan, the first
    sum multiplied by p fits inside the second sum. Induct on the first
    scan. At a hit use the target prefix before p*x, so the target of the
    current hit can never have been used for an earlier one. -/
theorem op_scaled (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o)
    (send : ∀ x y, rc_count Q e o x → U x → am_mul Q e o p x y → T y ∧ Within Q e o y n)
    (source : CountRead Q e o U m j u) (target : CountRead Q e o T n c s)
    (pu : am_mul Q e o p u r) : Within Q e o r s := by
  have rp := cd_axis w hp
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨l,hl,lp⟩ := (rc_cases hp).resolve_left np
  refine source (fun a _ v => ∀ b k t h, CountRead Q e o T b k t →
    (Within Q e o n b ∨ ∃ d, am_mul Q e o p a d ∧ Within Q e o d b) →
    am_mul Q e o p v h → Within Q e o h t) ?_ ?_ n c s r target
      (.inl ⟨o,rc_null am_refl,(zero n).2⟩) pu
  · intro _ _ v _ _ vo b k t h read _ pv
    exact ⟨t,(count_read_counts w read).2.2,
      (ag_rows w (am_rev ((am_zero w pv).mpr (.inr vo))) am_refl am_refl).mp (zero t).1⟩
  intro a x _ v _ y ha ih ax step b k t h read bound py
  have hx := rc_succ ha ax
  obtain ⟨d,hd,px⟩ := cd_mul w hp hx
  obtain ⟨m,_,pa⟩ := cd_mul w hp ha
  have mp := ag_distrib w ax pa (am_one_right w rp) px
  have restrict : Within Q e o n b ∨ Within Q e o d b := by
    rcases bound with nb|⟨q,pq,z,hz,qz⟩
    · exact .inl nb
    exact .inr ⟨z,hz,(ag_rows w (am_congr w pq px am_refl am_refl) am_refl am_refl).mp qz⟩
  rcases step with ⟨ux,_,vx⟩|⟨_,_,vy⟩
  · have db := restrict.elim (within_trans w (send x d hx ux px).2) id
    have nd : ¬ SameRow Q d o := fun eq => ((am_zero w px).mp eq).elim np (roc_live w ha ax)
    obtain ⟨f',j',u',v',old,fd,ud,vt⟩ := op_before w read hd nd
      (fun _ eq => (send x _ hx ux (am_move w px am_refl am_refl eq)).1) db
    obtain ⟨z,ml⟩ := (an_group w).reversible.toProbeSum.total m l
    have zf := rc_injective w ((rc_add_step w lp ml).mp mp) fd am_refl
    obtain ⟨r',pv,_⟩ := am_total w rp v
    have ru := ih f' j' u' r' old (.inr ⟨m,pa,l,hl,(ag_rows w am_refl am_refl zf).mp ml⟩) pv
    exact within_trans w ((op_shift w (an_swap w (ag_distrib w vx pv px py))
      (an_swap w ud)).mpr ru) vt
  refine ih b k t h read ?_ (am_move w py am_refl (am_rev vy) am_refl)
  exact restrict.elim Or.inl (fun db => .inr ⟨m,pa,within_trans w ⟨p,hp,mp⟩ db⟩)

/-- A sum larger than its positive endpoint must include a proper hit.
    Without such a hit it is either zero or the single final hit. -/
theorem op_interior (w : rw_marked Q e o f M D P) (read : CountRead Q e o T n c s)
    (large : ¬ Within Q e o s n) :
    ∃ d, rc_count Q e o d ∧ T d ∧ ¬ SameRow Q d n := by
  let Found := ∃ d, rc_count Q e o d ∧ T d ∧ ¬ SameRow Q d n
  have scan : Found ∨ SameRow Q s o ∨ (Within Q e o n n ∧ SameRow Q s n) := by
    refine read (fun a _ u => Found ∨ SameRow Q u o ∨ (Within Q e o n a ∧ SameRow Q u n))
      (fun _ _ _ _ _ uo => .inr (.inl uo)) ?_
    intro a b _ u _ v ha ih ab step
    rcases step with ⟨tb,_,ub⟩|⟨_,_,uv⟩
    · rcases hs_row_cases w b n with bn|diff
      · have nb : Within Q e o n b := ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev bn)⟩
        rcases ih with found|uo|⟨na,_⟩
        · exact .inl found
        · exact .inr (.inr ⟨nb,am_trans (am_rev ((rc_add_zero w uo).mp (an_swap w ub))) bn⟩)
        exact (read_no_back w ⟨e,count_one w,am_one_live w,ab⟩
          (within_trans w ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr bn⟩ na)).elim
      exact .inl ⟨b,rc_succ ha ab,tb,diff⟩
    rcases ih with found|uo|⟨na,un⟩
    · exact .inl found
    · exact .inr (.inl (am_trans (am_rev uv) uo))
    exact .inr (.inr ⟨within_trans w na ⟨e,count_one w,ab⟩,am_trans (am_rev uv) un⟩)
  rcases scan with found|so|⟨_,sn⟩
  · exact found
  · exact (large ⟨n,(count_read_counts w read).1,(ag_rows w (am_rev so) am_refl am_refl).mp
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) n).1⟩).elim
  exact (large ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr sn⟩).elim

#print axioms op_before
#print axioms op_scaled
#print axioms op_interior
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
