import CountLength
import CountTotient
import CountOdd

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

/-- Once a positive endpoint has been visited, the divisor scan has
    counted at least the unit and both readings are live. -/
theorem divisor_prefix_live (w : rw_marked Q e o f M D P) (hp : rc_count Q e o p)
    (read : CountRead Q e o (fun x => CountDvd Q e o x p) n c s) (nn : ¬ SameRow Q n o) :
    (¬ SameRow Q c o) ∧ ¬ SameRow Q s o := by
  refine (read (fun x j u => rc_count Q e o j ∧ rc_count Q e o u ∧
    ((¬ SameRow Q x o) → (¬ SameRow Q j o) ∧ ¬ SameRow Q u o)) ?_ ?_).2.2 nn
  · exact fun _ _ _ ao jo uo => ⟨rc_null jo,rc_null uo,fun h => (h ao).elim⟩
  rintro a b j u k v ha ⟨hj,hu,ih⟩ ab (⟨_,jk,ub⟩|⟨miss,jk,uv⟩)
  · exact ⟨rc_succ hj jk,count_add w hu (rc_succ ha ab) ub,fun nb =>
      ⟨roc_live w hj jk,fun vo => nb (ro_proper w (roc_nonnegative w hu)
        (roc_nonnegative w (rc_succ ha ab)) ((ag_rows w am_refl am_refl vo).mp ub)).2⟩⟩
  have na : ¬ SameRow Q a o := by
    intro ao
    have eb := (rc_add_zero w ao).mp (an_swap w ab)
    exact miss ⟨p,hp,am_move w am_one_left eb am_refl am_refl⟩
  exact ⟨count_move w hj jk,count_move w hu uv,fun _ =>
    ⟨fun ko => (ih na).1 (am_trans jk ko),fun vo => (ih na).2 (am_trans uv vo)⟩⟩

/-- Returning the unit in either channel forces every hit so far to
    have been the unit itself. -/
theorem divisor_prefix_single (w : rw_marked Q e o f M D P) (hp : rc_count Q e o p)
    (read : CountRead Q e o (fun x => CountDvd Q e o x p) n c s)
    (one : SameRow Q c e ∨ SameRow Q s e)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
    (bound : Within Q e o x n) (xp : CountDvd Q e o x p) : SameRow Q x e := by
  let Hit := fun d => CountDvd Q e o d p
  refine (read (fun b k v => CountRead Q e o Hit b k v ∧
    ((SameRow Q k e ∨ SameRow Q v e) → Within Q e o x b → SameRow Q x e)) ?_ ?_).2 one bound
  · refine fun _ _ _ ao jo uo => ⟨count_read_start ao jo uo,?_⟩
    intro h _
    rcases h with je|ue
    · exact (am_one_live w (am_trans (am_rev je) jo)).elim
    exact (am_one_live w (am_trans (am_rev ue) uo)).elim
  rintro a b j u k v ha ⟨old,ih⟩ ab step
  refine ⟨count_read_next ha old ab step,?_⟩
  intro h xb
  rcases step with ⟨_,jk,ub⟩|⟨miss,jk,uv⟩
  · have ao : SameRow Q a o := by
      rcases hs_row_cases w a o with same|na
      · exact same
      obtain ⟨nj,nu⟩ := divisor_prefix_live w hp old na
      rcases h with ke|ve
      · exact (nj (rc_injective w jk
          ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 ke)).elim
      have part := count_partition w (count_read_counts w old).2.2 (rc_succ ha ab)
        ((ag_rows w am_refl am_refl ve).mp ub)
      exact (part.elim (fun left => nu left.1) (fun right => roc_live w ha ab right.2)).elim
    rcases odd_upper w ab xb with ⟨r,hr,xr⟩|same
    · exact (nx (ro_proper w (roc_nonnegative w hx) (roc_nonnegative w hr)
        ((ag_rows w am_refl am_refl ao).mp xr)).1).elim
    exact am_trans same (am_rev ((rc_add_zero w ao).mp (an_swap w ab)))
  have xa := (odd_upper w ab xb).resolve_right (fun same => miss (cd_move w xp same am_refl))
  exact ih (h.elim (fun ke => .inl (am_trans jk ke)) (fun ve => .inr (am_trans uv ve))) xa

/-- A proper factor lies in the prefix ending one step before p. -/
theorem proper_prefix (w : rw_marked Q e o f M D P) (np : ¬ SameRow Q p o)
    (ap : IntrinsicSum Q a e p) (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (xy : am_mul Q e o x y p) (uy : ¬ SameRow Q y e) : Within Q e o x a := by
  obtain ⟨r,hr,nr,xr⟩ := cd_drop w hx hy np xy uy
  obtain ⟨d,hd,dr⟩ := (rc_cases hr).resolve_left nr
  obtain ⟨s,xd⟩ := (an_group w).reversible.toProbeSum.total x d
  have sa := rc_injective w ((rc_add_step w dr xd).mp xr) ap am_refl
  exact ⟨d,hd,(ag_rows w am_refl am_refl sa).mp xd⟩

theorem divisor_detect (w : rw_marked Q e o f M D P)
    (read : DivisorRead Q e o p c s)
    (test : IntrinsicSum Q e e c ∨ IntrinsicSum Q p e s) : CountPrime Q e o p := by
  obtain ⟨np,r⟩ := read
  have hp := (count_read_counts w r).1
  obtain ⟨a,j,u,ha,old,ap,step⟩ := (count_read_cases r).resolve_left (fun h => np h.1)
  obtain ⟨_,jc,us⟩ := step.resolve_right (fun miss => miss.1 (cd_self w hp))
  have h : SameRow Q j e ∨ SameRow Q u e := by
    rcases test with two|sum
    · exact .inl (rc_injective w jc two am_refl)
    exact .inr ((an_group w).cancel (an_swap w us) sum am_refl)
  have na : ¬ SameRow Q a o := by
    intro ao
    rcases count_read_cases old with ⟨_,jo,uo⟩|⟨b,_,_,hb,_,ba,_⟩
    · exact h.elim (fun je => am_one_live w (am_trans (am_rev je) jo))
        (fun ue => am_one_live w (am_trans (am_rev ue) uo))
    exact roc_live w hb ba ao
  have ue := fun pe => na (rc_injective w ap
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 pe)
  refine ⟨hp,np,ue,?_⟩
  intro x y hx hy xy
  rcases hs_row_cases w y e with ye|uy
  · exact .inr ye
  exact .inl (divisor_prefix_single w hp old h hx (fun xo => np ((am_zero w xy).mpr (.inl xo)))
    (proper_prefix w np ap hx hy xy uy) ⟨y,hy,xy⟩)

/-- The running count is bounded by the endpoint. Equality forces every
    earlier positive row to pass the test, up to its representative. -/
theorem full_read (w : rw_marked Q e o f M D P) {T : X → Prop}
    (read : CountRead Q e o T n c s) (cn : SameRow Q c n)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
    (bound : Within Q e o x n) : ∃ y, SameRow Q x y ∧ T y := by
  refine (read (fun b k _ => Within Q e o k b ∧
    (SameRow Q k b → Within Q e o x b → ∃ y, SameRow Q x y ∧ T y)) ?_ ?_).2 cn bound
  · intro a j u ao jo _
    refine ⟨⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_trans jo (am_rev ao))⟩,?_⟩
    rintro _ ⟨d,hd,xd⟩
    exact (nx (ro_proper w (roc_nonnegative w hx) (roc_nonnegative w hd)
      ((ag_rows w am_refl am_refl ao).mp xd)).1).elim
  rintro a b j u k v _ ⟨⟨d,hd,jd⟩,ih⟩ ab (⟨hit,jk,_⟩|⟨_,jk,_⟩)
  · refine ⟨⟨d,hd,an_swap w (az_rotate w (an_swap w jd) jk ab)⟩,?_⟩
    intro kb xb
    rcases odd_upper w ab xb with xa|same
    · exact ih (rc_injective w jk ab kb) xa
    exact ⟨b,same,hit⟩
  obtain ⟨t,de⟩ := (an_group w).reversible.toProbeSum.total d e
  refine ⟨⟨t,rc_succ hd de,(ag_rows w jk am_refl am_refl).mp (az_rotate w jd de ab)⟩,?_⟩
  intro kb _
  exact (read_no_back w ⟨e,count_one w,am_one_live w,ab⟩
    ⟨d,hd,(ag_rows w (am_trans jk kb) am_refl am_refl).mp jd⟩).elim

theorem totient_detect (w : rw_marked Q e o f M D P) (phi : CountTotient Q e o p t)
    (tp : IntrinsicSum Q t e p) : CountPrime Q e o p := by
  obtain ⟨np,s,r⟩ := phi
  have hp := (count_read_counts w r).1
  have ne : ¬ SameRow Q p e := by
    intro pe
    have te := totient_unique w ⟨np,s,r⟩ (readings_unit w).2 pe
    have to' := rc_injective w tp ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 pe
    exact am_one_live w (am_trans (am_rev te) to')
  obtain ⟨a,j,u,_,old,ap,step⟩ := (count_read_cases r).resolve_left (fun h => np h.1)
  have miss : ¬ UnitResidue Q e o p p := fun hit =>
    ne ((count_inverse_iff w hp hp np).mpr hit p hp (cd_self w hp) (cd_self w hp))
  have jt := (step.resolve_left (fun h => miss h.1)).2.1
  have ja := am_trans jt (rc_injective w tp ap am_refl)
  refine ⟨hp,np,ne,?_⟩
  intro x y hx hy xy
  rcases hs_row_cases w y e with ye|uy
  · exact .inr ye
  have nx := fun xo => np ((am_zero w xy).mpr (.inl xo))
  obtain ⟨z,xz,hit⟩ := full_read w old ja hx nx (proper_prefix w np ap hx hy xy uy)
  have inv := unit_residue_move w hp np (count_move w hx xz) am_refl (am_rev xz) hit
  exact .inl ((count_inverse_iff w hx hp np).mpr inv x hx (cd_self w hx) ⟨y,hy,xy⟩)

/-- The four measurements are made at one and the same endpoint. Each
    equation separately detects the immediate images of the counts. -/
def CountAgreement (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ x, rc_count Q e o x → (¬ SameRow Q x o) →
    (∃ c s t l, DivisorRead Q e o x c s ∧ CountTotient Q e o x t ∧ CountLength Q e o x l) ∧
    ∀ c s t l, DivisorRead Q e o x c s → CountTotient Q e o x t → CountLength Q e o x l →
      (CountCover Q e o x ↔ SameRow Q l e) ∧
      (CountCover Q e o x ↔ IntrinsicSum Q e e c) ∧
      (CountCover Q e o x ↔ IntrinsicSum Q x e s) ∧
      (CountCover Q e o x ↔ IntrinsicSum Q t e x)

theorem count_agreement (w : rw_marked Q e o f M D P) : CountAgreement Q e o := by
  intro x hx nx
  constructor
  · obtain ⟨c,s,r,_⟩ := divisor_read_exists w hx nx
    obtain ⟨t,phi,_⟩ := totient_exists w hx nx
    obtain ⟨l,len⟩ := tally_exists w (length_weight w) hx nx
    exact ⟨c,s,t,l,r,phi,len⟩
  intro c s t l r phi len
  have prime := (count_image_prime w hx nx).symm
  exact ⟨prime.trans ⟨fun h => tally_unique w (length_weight w) len ((length_prime w).mpr h),
      fun le => (length_prime w).mp (tally_move w len am_refl le)⟩,
    prime.trans ⟨fun h => (divisor_prime w h r).1,fun two => divisor_detect w r (.inl two)⟩,
    prime.trans ⟨fun h => (divisor_prime w h r).2,fun sum => divisor_detect w r (.inr sum)⟩,
    prime.trans ⟨fun h => totient_prime w h phi,totient_detect w phi⟩⟩

#print axioms divisor_prefix_live
#print axioms divisor_prefix_single
#print axioms proper_prefix
#print axioms divisor_detect
#print axioms full_read
#print axioms totient_detect
#print axioms CountAgreement
#print axioms count_agreement
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
