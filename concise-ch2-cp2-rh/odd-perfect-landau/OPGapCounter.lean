import OPGapSieve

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

/-- Both fixed tests can hold at the same arbitrarily late composite
    norm. Retain one prime beyond m together with every test through m.
    The progression excludes even the existence of a turn at 2x+t. -/
theorem op_gap_counter (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (hm : rc_count Q e o m) (hk : rc_count Q e o k) :
    ∃ x a b u, rc_count Q e o x ∧ Smaller Q e o m x ∧ CountDvd Q e o d x ∧
      am_mul Q e o x x a ∧ IntrinsicSum Q a e b ∧ IntrinsicSum Q x x u ∧
      (¬ CountPrime Q e o b) ∧
      (∀ p, CountPrime Q e o p → Within Q e o p m → ¬ CountDvd Q e o p b) ∧
      ∀ g z, rc_count Q e o g → Within Q e o g k → IntrinsicSum Q u g z → ¬ TurnRoot Q e o z := by
  have law := an_group w
  have plus := law.reversible.toProbeSum.total
  have zero := law.reversible.toProbeSum.zero (ra_origin w)
  have hd := rc_succ (count_one w) two
  have pd : CountPrime Q e o d :=
    ⟨hd,roc_live w (count_one w) two,fun de => am_one_live w (rc_injective w two (zero e).1 de),
      fun _ _ hi hj => factor_two w hi hj two⟩
  obtain ⟨j,md⟩ := plus m d
  have hj := count_add w hm hd md
  obtain ⟨y,c,s,hy,_,yy,ce,⟨p,hp,ps⟩,avoid⟩ := op_avoid w hj
  have jp := (op_bound w hp.1 hj).resolve_left (fun pj => avoid p hp pj ps)
  obtain ⟨r,hr,_,jr⟩ := jp
  have le : Within Q e o j p := ⟨r,hr,jr⟩
  obtain ⟨f',hf,nf,all⟩ := count_common_multiple w hp.1
  obtain ⟨x,u,hx,px,xu,xy,blocked⟩ := op_gap_far w two three four hf nf hy hk hp.1
  obtain ⟨a,_,xx⟩ := cd_mul w hx hx
  obtain ⟨b,ae⟩ := plus a e
  have preserve : ∀ q, CountPrime Q e o q → Within Q e o q p →
      (CountDvd Q e o q b ↔ CountDvd Q e o q s) := by
    intro q hq qp
    have eq := crt_restrict w hq.1 hq.2.1 (all q hq.1 hq.2.1 qp) xy
    have bs := residue_add_right w hq.1 hq.2.1
      (residue_mul w hq.1 hq.2.1 eq eq xx yy) (count_one w) ae ce
    exact ⟨residue_dvd_transport w hq.1 bs,residue_dvd_transport w hq.1 (residue_symm bs)⟩
  have clear : ∀ q, CountPrime Q e o q → Within Q e o q j → ¬ CountDvd Q e o q b :=
    fun q hq qj qb => avoid q hq qj ((preserve q hq (within_trans w qj le)).mp qb)
  have dx := (cd_decide w hd hx).resolve_right (fun miss =>
    clear d pd ⟨m,hm,an_swap w md⟩ (op_square_odd w two hx miss xx ae).1)
  have mx := (op_bound w hx hm).resolve_left (fun xm => read_no_back w px
    (within_trans w xm (within_trans w ⟨d,hd,md⟩ le)))
  have nx : ¬ SameRow Q x o := fun xo => read_no_back w px
    ⟨p,hp.1,(ag_rows w (am_rev xo) am_refl am_refl).mp (zero p).1⟩
  obtain ⟨v,hv,_,pv⟩ := id px
  have pb := (preserve p hp ⟨o,rc_null am_refl,(zero p).2⟩).mpr ps
  exact ⟨x,a,b,u,hx,mx,dx,xx,ae,xu,fun prime =>
    (op_sieve w hx nx xx ae).mp prime p hp ⟨v,hv,pv⟩ pb,
    fun q hq qm => clear q hq (within_trans w qm ⟨d,hd,md⟩),blocked⟩

#print axioms op_gap_counter
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
