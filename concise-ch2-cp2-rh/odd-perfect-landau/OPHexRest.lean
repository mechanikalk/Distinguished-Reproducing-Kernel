import OPHexBlock

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f f' a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Retain the odd returns of the square remainder and
    every prime dividing it, in particular three. -/
theorem op_hex_rest (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (pd : CountPrime Q e o d)
    (hp : CountPrime Q e o p) (pt : ¬ CountDvd Q e o p t)
    (pow : rpow_at Q e o p k a) (ta : am_mul Q e o t a n)
    (base : DivisorRead Q e o r c v) (or' : ¬ CountDvd Q e o d r)
    (ov : ¬ CountDvd Q e o d v) (vn : CountDvd Q e o v n) :
    OPFreePeriod Q e o d p r ∧
      ∀ q, CountPrime Q e o q → CountDvd Q e o q r → OPFreePeriod Q e o d p q := by
  refine row_count_descent w (fun x => ∀ i b, DivisorRead Q e o x i b →
    (¬ CountDvd Q e o d x) → (¬ CountDvd Q e o d b) → CountDvd Q e o b n →
    OPFreePeriod Q e o d p x ∧
      ∀ q, CountPrime Q e o q → CountDvd Q e o q x → OPFreePeriod Q e o d p q)
    ?_ (count_read_counts w base.2).1 c v base or' ov vn
  intro x hx ih i b scan ox ob bn
  rcases hs_row_cases w x e with xe|ne
  · have de : ¬ CountDvd Q e o d e := by
      rintro ⟨u,hu,du⟩
      exact pd.2.2.1 (factor_one w pd.1 hu du).1
    refine ⟨⟨e,x,de,rpow_one w (cd_axis w hx),residue_of_row w hp.1 hp.2.1 hx xe⟩,?_⟩
    intro q hq qx
    obtain ⟨u,hu,qu⟩ := cd_move w qx am_refl xe
    exact (hq.2.2.1 (factor_one w hq.1 hu qu).1).elim
  obtain ⟨q,hq,qx⟩ := count_prime_factor w hx scan.1 ne
  obtain ⟨j,y,m,h,g,l,u,tj,full,ym,free,power,rest,_,gu⟩ := op_split_read w hq scan
  obtain ⟨hm,_,hu⟩ := count_read_counts w rest.2
  obtain ⟨hy,_,hg⟩ := count_read_counts w power.2
  have ye : ¬ SameRow Q y e := fun eq =>
    free (cd_move w qx am_refl (am_congr w ym am_one_left eq am_refl))
  have gb : CountDvd Q e o g b := ⟨u,hu,gu⟩
  have ub : CountDvd Q e o u b := ⟨g,hg,aq_comm w gu (cd_axis w hu)⟩
  have back := op_hex_block w two three hp pt pow ta hq (fun dq => ox (cd_trans w dq qx))
    full ((multiplicity_support w hq tj).mp qx) power (fun dg => ob (cd_trans w dg gb))
    (cd_trans w gb bn)
  have my := aq_comm w ym (cd_axis w hm)
  obtain ⟨right,other⟩ := ih m hm (cd_drop w hm hy scan.1 my ye) l u rest
    (fun dm => ox (cd_trans w dm ⟨y,hy,my⟩)) (fun du => ob (cd_trans w du ub)) (cd_trans w ub bn)
  have left : OPFreePeriod Q e o d p y := by
    obtain ⟨k',z,miss,qk,ze⟩ := back
    obtain ⟨f',yk,fe⟩ := op_period_swap w hp.1 hp.2.1 full qk ze
    exact ⟨k',f',miss,yk,fe⟩
  refine ⟨op_period_pair w pd hp.1 hp.2.1 ym left right,?_⟩
  intro z hz zx
  rcases hs_row_cases w q z with qz|diff
  · obtain ⟨k',u',miss,qk,ue⟩ := back
    exact ⟨k',u',miss,rpow_move w qk qz am_refl am_refl,ue⟩
  exact other z hz ((count_euclid w hz hy hm ym zx).resolve_left (fun zy =>
    (multiplicity_support w hz ((multiplicity_power w hq full z).2 diff)).mp zy am_refl))

#print axioms op_hex_rest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
