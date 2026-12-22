import PairedRoots

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Divide the input by the doubled unit. If the divisor test fails,
    the recovered remainder has exactly the row of the unit. -/
theorem op_odd (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hx : rc_count Q e o x) (odd : ¬ CountDvd Q e o d x) :
    CongruentCount Q e o d x e := by
  have hd := rc_succ (count_one w) two
  have nd := roc_live w (count_one w) two
  obtain ⟨q,r,hq,hr,⟨b,hb,nb,rb⟩,a,dq,ar⟩ := residue_exists w hx hd nd
  obtain ⟨t,ht,tb⟩ := (rc_cases hb).resolve_left nb
  obtain ⟨u,rt⟩ := (an_group w).reversible.toProbeSum.total r t
  have ue := rc_injective w ((rc_add_step w tb rt).mp rb) two am_refl
  rcases count_partition w hr ht ((ag_rows w am_refl am_refl ue).mp rt) with ⟨ro,_⟩|⟨re,_⟩
  · exact (odd ⟨q,hq,am_move w dq am_refl am_refl ((rc_add_zero w ro).mp ar)⟩).elim
  exact residue_symm (residue_add_multiple w (count_one w) hd nd hq dq
    (an_swap w ((ag_rows w am_refl re am_refl).mp ar)))

/-- The two totals in the original divisor scan have a common
    remainder throughout. A hit adds one unit and one odd divisor. -/
theorem op_scan (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (odd : ¬ CountDvd Q e o d n) (read : DivisorRead Q e o n c s) :
    CongruentCount Q e o d s c := by
  have hd := rc_succ (count_one w) two
  have nd := roc_live w (count_one w) two
  refine read.2 (fun _ j u => CongruentCount Q e o d u j) ?_ ?_
  · exact fun _ _ _ _ jo uo => residue_of_row w hd nd (rc_null uo) (am_trans uo (am_rev jo))
  rintro a b j u k v ha ih ab (⟨bn,jk,ub⟩|⟨_,jk,uv⟩)
  · have oddb := fun db => odd (cd_trans w db bn)
    exact residue_add w hd nd ih (op_odd w two (rc_succ ha ab) oddb) ub jk
  obtain ⟨hu,hj⟩ := residue_counts w hd ih
  exact residue_trans w hd (residue_symm (residue_of_row w hd nd hu uv))
    (residue_trans w hd ih (residue_of_row w hd nd hj jk))

/-- Perfection forces an even number of divisor rows at any odd
    endpoint. The endpoint itself is included in both readings. -/
theorem op_perfect (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (odd : ¬ CountDvd Q e o d n) (read : DivisorRead Q e o n c s)
    (perfect : IntrinsicSum Q n n s) :
    CountEven Q e o c ∧ ¬ CountPrime Q e o n := by
  have hd := rc_succ (count_one w) two
  have hn := (count_read_counts w read.2).1
  obtain ⟨a,_,dn⟩ := cd_mul w hd hn
  have g := an_group w
  have ds := am_move w dn am_refl am_refl
    (g.single (ad_right w g two am_one_left am_one_left dn) perfect)
  obtain ⟨k,hk,dk⟩ := residue_dvd_transport w hd (op_scan w two odd read) ⟨n,hn,ds⟩
  exact ⟨⟨k,hk,ad_right w g two am_one_left am_one_left dk⟩,
    fun hp => hp.2.2.1 (g.cancel perfect (divisor_prime w hp read).2 am_refl)⟩

/-- The same remainder comparison applied twice shows that an odd
    input can give a prime at its square plus one only at the unit. -/
theorem op_square_odd (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hx : rc_count Q e o x) (odd : ¬ CountDvd Q e o d x)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e b) :
    CountDvd Q e o d b ∧ (CountPrime Q e o b ↔ SameRow Q x e) := by
  have hd := rc_succ (count_one w) two
  have nd := roc_live w (count_one w) two
  have xe := op_odd w two hx odd
  have square := residue_mul w hd nd xe xe xx am_one_left
  have bd := residue_add w hd nd square (residue_refl w (count_one w) hd nd) ae two
  have div := residue_dvd_transport w hd (residue_symm bd) (cd_self w hd)
  refine ⟨div,?_,?_⟩
  · intro prime
    obtain ⟨k,hk,dk⟩ := div
    have same := count_prime_even w prime two hk
      (ad_right w (an_group w) two am_one_left am_one_left dk)
    exact (factor_one w hx hx (am_move w xx am_refl am_refl (rc_injective w ae two same))).1
  intro unit
  have one := am_congr w xx am_one_left unit unit
  have eb := (ag_rows w one am_refl am_refl).mp ae
  have nb := roc_live w (count_one w) eb
  have zero := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  exact ⟨rc_succ (count_one w) eb,nb,fun be => am_one_live w (rc_injective w eb zero be),
    fun _ _ hr hs => factor_two w hr hs eb⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Keep the actual coordinate x fixed in both directions. If p divides
    the norm of x+i, the same generator divides that point and p. -/
theorem op_line (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hx : rc_count Q e o x) (xx : am_mul Q e o x x a)
    (ae : IntrinsicSum Q a e b) (xi : IntrinsicSum Q x i z) :
    Gaussian Q e o i z ∧ NormAt Q e o z b ∧
      (CountPrime Q e o b ↔ PrimeEquation Q e o i z) := by
  have ie := am_one_right w (turn_axis w hi)
  have one : Whole Q e o e := .inl (count_one w)
  have hz : Gaussian Q e o i z := ⟨x,e,i,.inl hx,one,ie,xi⟩
  have zb := (norm_squares w hi (.inl hx) one ie xi xx am_one_left ae).1
  refine ⟨hz,zb,fun hp => count_prime_norm w hi hp hz zb,?_⟩
  intro prime
  have atom := (prime_iff_atom w hi).mp prime
  have hb := rc_succ (count_mul w hx hx xx) ae
  have nb := roc_live w (count_mul w hx hx xx) ae
  have ub : ¬ SameRow Q b e := fun be =>
    atom.2.2.1 ((unit_iff_norm w hi hz).mpr (row_norm_transport w zb be))
  obtain ⟨p,hp,k,hk,pk⟩ := count_prime_factor w hb nb ub
  obtain ⟨t,zt,prod⟩ := id zb
  have ht := gaussian_star w hi hz zt
  have pb : Divides Q e o i p b := ⟨k,gaussian_real w hi (.inl hk),pk⟩
  have nz := root_column w hi hp hx xi
  have nt : ¬ Divides Q e o i p t := fun pt =>
    nz (divides_star w hi pt (rc_self w hp.1) (am_star_rev w zt))
  obtain ⟨d,hd,⟨u,hu,du⟩,dz,gen⟩ :=
    row_euclidean_generator w hi (gaussian_real w hi (.inl hp.1)) hz
  have nd : ¬ SameRow Q d o := fun h => hp.2.1 ((am_zero w du).mpr (.inl h))
  have nu : ¬ LatticeUnit Q e o i u := fun unit =>
    nz (divides_trans w hi ((reverse_factor w nd hu du).mpr unit) dz)
  have non : ¬ LatticeUnit Q e o i d := by
    rintro ⟨_,v,hv,dv⟩
    exact nt (generator_cancel w hi
      (fun S lin sp sz => lin.2 hv (gen S lin sp sz) (am_reverse w dv)) ht prod pb)
  have dp := (count_prime_factor_norms w hi hp hd hu non nu du).1
  obtain ⟨v,hv,dv⟩ := dz
  have vu := (atom.2.2.2 d v hd hv dv).resolve_left non
  have pe := norm_mul w dp (unit_norm w hi vu) dv zb
  have bp := am_congr w pe (am_one_right w (ad_axis w pe)) am_refl am_refl
  exact ⟨hb,nb,ub,fun r s hr hs rs =>
    hp.2.2.2 r s hr hs (am_move w rs am_refl am_refl bp)⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Move the input beyond any fixed bound and exclude every prime up to
    that bound at once. The excluded interval ends at the prescribed bound m. -/
theorem op_avoid (w : rw_marked Q e o f M D P) (hm : rc_count Q e o m) :
    ∃ x a b, rc_count Q e o x ∧ Smaller Q e o m x ∧ am_mul Q e o x x a ∧
      IntrinsicSum Q a e b ∧
      (∃ p, CountPrime Q e o p ∧ CountDvd Q e o p b) ∧
      ∀ p, CountPrime Q e o p → Within Q e o p m → ¬ CountDvd Q e o p b := by
  have g := an_group w
  have plus := g.reversible.toProbeSum.total
  obtain ⟨j,mj⟩ := plus m e
  have hj := rc_succ hm mj
  obtain ⟨x,hx,nx,all⟩ := count_common_multiple w hj
  obtain ⟨r,hr,jr⟩ := divisor_within w hj nx (all j hj (roc_live w hm mj)
    ⟨o,rc_null am_refl,(g.reversible.toProbeSum.zero (ra_origin w) j).2⟩)
  obtain ⟨t,rt⟩ := plus r e
  obtain ⟨a,ha,xx⟩ := cd_mul w hx hx
  obtain ⟨b,ae⟩ := plus a e
  have na : ¬ SameRow Q a o := fun ao => ((am_zero w xx).mp ao).elim nx nx
  have ub : ¬ SameRow Q b e := fun be =>
    na (rc_injective w ae (g.reversible.toProbeSum.zero (ra_origin w) e).1 be)
  refine ⟨x,a,b,hx,⟨t,rc_succ hr rt,roc_live w hr rt,az_rotate w mj (an_swap w rt) jr⟩,
    xx,ae,count_prime_factor w (rc_succ ha ae) (roc_live w ha ae) ub,?_⟩
  intro p hp pm pb
  have px := all p hp.1 hp.2.1 (within_trans w pm ⟨e,count_one w,mj⟩)
  have pa := cd_trans w px (show CountDvd Q e o x a from ⟨x,hx,xx⟩)
  obtain ⟨k,hk,pk⟩ := cd_diff w hp.1 (count_one w) pa pb ae
  exact hp.2.2.1 (factor_one w hp.1 hk pk).1

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

theorem op_bound (w : rw_marked Q e o f M D P) (hr : rc_count Q e o r) (hx : rc_count Q e o x) :
    Within Q e o r x ∨ Smaller Q e o x r := by
  rcases rc_distance w hr hx with ⟨k,hk,rk|xk⟩
  · exact .inl ⟨k,hk,rk⟩
  rcases hs_row_cases w k o with ko|nk
  · exact .inl ⟨o,rc_null am_refl,
      (rc_add_zero w am_refl).mpr (am_rev ((rc_add_zero w ko).mp xk))⟩
  exact .inr ⟨k,hk,nk,xk⟩

/-- If both factors exceed x, their product would have to exceed
    the square by at least two positive summands. -/
theorem op_small (w : rw_marked Q e o f M D P) (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e b)
    (hr : rc_count Q e o r) (hs : rc_count Q e o s) (rs : am_mul Q e o r s b) :
    Within Q e o r x ∨ Within Q e o s x := by
  rcases op_bound w hr hx with le|⟨u,hu,nu,xu⟩
  · exact .inl le
  rcases op_bound w hs hx with le|⟨v,hv,nv,xv⟩
  · exact .inr le
  obtain ⟨y,hy,yv⟩ := cd_mul w hx hv
  obtain ⟨z,hz,zs⟩ := cd_mul w hu hs
  obtain ⟨t,_,xs⟩ := cd_mul w hx hs
  have g := an_group w
  have ay := ag_distrib w xv xx yv xs
  have tz := ad_right w g xu xs zs rs
  obtain ⟨k,yz⟩ := g.reversible.toProbeSum.total y z
  have ke := g.cancel (az_rotate w ay yz tz) ae am_refl
  have ns : ¬ SameRow Q s o := fun so => nx
    (ro_proper w (roc_nonnegative w hx) (roc_nonnegative w hv)
      ((ag_rows w am_refl am_refl so).mp xv)).1
  rcases count_partition w hy hz ((ag_rows w am_refl am_refl ke).mp yz) with ⟨yo,_⟩|⟨_,zo⟩
  · exact (((am_zero w yv).mp yo).elim nx nv).elim
  exact (((am_zero w zs).mp zo).elim nu ns).elim

/-- The cutoff moves with the input. The positive input condition
    excludes the unit value of the polynomial at the origin. -/
theorem op_sieve (w : rw_marked Q e o f M D P) (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e b) :
    CountPrime Q e o b ↔
      ∀ p, CountPrime Q e o p → Within Q e o p x → ¬ CountDvd Q e o p b := by
  have ha := count_mul w hx hx xx
  have hb := rc_succ ha ae
  have nb := roc_live w ha ae
  have na : ¬ SameRow Q a o := fun ao => ((am_zero w xx).mp ao).elim nx nx
  have ub : ¬ SameRow Q b e := fun be => na
    (rc_injective w ae ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 be)
  constructor
  · rintro prime p hp px ⟨k,hk,pk⟩
    have ke := (prime.2.2.2 p k hp.1 hk pk).resolve_left hp.2.2.1
    have bp := am_congr w pk (am_one_right w (cd_axis w hp.1)) am_refl ke
    obtain ⟨t,ht,pt⟩ := within_trans w px (count_square_bound w hx xx)
    exact read_no_back w ⟨e,count_one w,am_one_live w,ae⟩
      ⟨t,ht,(ag_rows w (am_rev bp) am_refl am_refl).mp pt⟩
  intro clear
  have ban : ∀ r, rc_count Q e o r → (¬ SameRow Q r e) →
      CountDvd Q e o r b → Within Q e o r x → False := by
    rintro r hr ur rb rx
    have nr : ¬ SameRow Q r o := by
      obtain ⟨_,_,prod⟩ := rb
      exact fun ro => nb ((am_zero w prod).mpr (.inl ro))
    obtain ⟨p,hp,pr⟩ := count_prime_factor w hr nr ur
    exact clear p hp (within_trans w (divisor_within w hp.1 nr pr) rx) (cd_trans w pr rb)
  rcases count_split w hb nb ub with prime|⟨r,s,hr,hs,rs,ur,us⟩
  · exact prime
  exact ((op_small w hx nx xx ae hr hs rs).elim
    (ban r hr ur ⟨s,hs,rs⟩)
    (ban s hs us ⟨r,hr,aq_comm w rs (cd_axis w hs)⟩)).elim

end

#print axioms op_odd
#print axioms op_scan
#print axioms op_perfect
#print axioms op_square_odd
#print axioms op_line
#print axioms op_avoid
#print axioms op_bound
#print axioms op_small
#print axioms op_sieve
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
