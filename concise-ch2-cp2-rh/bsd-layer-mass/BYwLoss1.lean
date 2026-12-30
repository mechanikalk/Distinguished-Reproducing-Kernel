import BYwLoss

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
variable {L : X}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- A positive all-index scan includes the value at each specified index. -/
theorem byw_scan_at (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F)
    (pos : ∀ a b, rc_count Q e o a → ¬ SameRow Q a o → F a b → rc_count Q e o b)
    (hp : CountPrime Q e o p) (pu : Within Q e o p u)
    (fee : F p x) (scan : BOScan Q e o F o u z) : Within Q e o x z := by
  obtain ⟨q,y,_,_,pq,qy,yz⟩ := (biv_seen w scan (fun a b ha na _ => pos a b ha na)).2
    p hp.1 hp.2.1 pu
  have xy := data.2.2 p q x y hp.1 hp.2.1 pq fee qy
  exact within_trans w ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr xy⟩ yz

/-- Compare the two scans by taking their difference first. The contribution
    at the specified prime survives all the other nonnegative differences. -/
theorem byw_scan_gain (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F) (out : BOData Q e o G)
    (inc : ∀ a b d, rc_count Q e o a → ¬ SameRow Q a o →
      F a b → G a d → Within Q e o b d)
    (hp : CountPrime Q e o p) (pu : Within Q e o p u)
    (low : F p o) (high : G p r) (cr : Within Q e o c r)
    (old : BOScan Q e o F o u x) (next : BOScan Q e o G o u z)
    (xc : IntrinsicSum Q x c y) : Within Q e o y z := by
  obtain ⟨H,data,add⟩ := bge_sub w out src
  have pos : ∀ a b, rc_count Q e o a → ¬ SameRow Q a o → H a b → rc_count Q e o b := by
    intro a b ha na ab
    obtain ⟨l,al⟩ := src.1 a ha na
    obtain ⟨v,av⟩ := out.1 a ha na
    obtain ⟨g,hg,lg⟩ := inc a l v ha na al av
    exact count_move w hg ((an_group w).cancel lg
      (an_swap w (add a b l v ha na ab al av)) am_refl)
  obtain ⟨d,hd,pd⟩ := pu
  obtain ⟨s,scan⟩ := bo_exists w data (rc_null am_refl) (count_add w hp.1 hd pd)
  obtain ⟨v,pv⟩ := data.1 p hp.1 hp.2.1
  have vr := (rc_add_zero w am_refl).mp (add p v o r hp.1 hp.2.1 pv low high)
  have vs := byw_scan_at w data pos hp ⟨d,hd,pd⟩ pv scan
  have rs := within_trans w ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev vr)⟩ vs
  have sx := bsp_diff_scan (F:=G) w src data
    (fun i a b d hi ni ia ib id' => add i d b a hi ni id' ib ia) next old scan
  exact bds_harmonic_add w (bo_inside w) (within_trans w cr rs) xc (an_swap w sx)

/-- A square factor uses the entire clearing at its own prime. -/
theorem byw_debt_square (w : rw_marked Q e o f M D P)
    (hJ : rc_count Q e o J) (hk : rc_count Q e o k) (hL : rc_count Q e o L)
    (hm : rc_count Q e o m) (hp : CountPrime Q e o p) (pu : Within Q e o p u)
    (root : BWnRoot Q e o p j) (gt : Smaller Q e o J j) (jl : CountDvd Q e o j L)
    (pp : am_mul Q e o p p d) (dm : CountDvd Q e o d m)
    (debt : BYwDebt Q e o J k L u m z) : Within Q e o L z := by
  obtain ⟨t,_,kL⟩ := cd_mul w hk hL
  obtain ⟨c,hc,jc⟩ := cd_trans w jl ⟨k,hk,aq_comm w kL (cd_axis w hL)⟩
  obtain ⟨v,cL⟩ := (an_group w).reversible.toProbeSum.total c L
  have hit : BYwFee Q e o J k L m p v :=
    ⟨j,d,root,pp,.inr ⟨gt,jl,t,c,c,L,kL,jc,hc,
      .inl ⟨cd_trans w ⟨p,hp.1,pp⟩ dm,am_refl⟩,.inl ⟨dm,am_refl⟩,cL⟩⟩
  exact within_trans w ⟨c,hc,an_swap w cL⟩
    (byw_scan_at w (byw_fee_data w hJ hk hL hm)
      (fun _ _ => byw_fee_count w hJ hk hL hm) hp pu hit debt)

/-- On adjoining p to b, retain the old charges and add the price
    determined by the actual root of p. -/
theorem byw_debt_step (w : rw_marked Q e o f M D P)
    (hJ : rc_count Q e o J) (hk : rc_count Q e o k) (hL : rc_count Q e o L)
    (hb : rc_count Q e o b) (hp : CountPrime Q e o p) (pu : Within Q e o p u)
    (root : BWnRoot Q e o p j) (gt : Smaller Q e o J j) (jl : CountDvd Q e o j L)
    (pb : am_mul Q e o p b m) (no : ¬ CountDvd Q e o p b)
    (kL : am_mul Q e o k L t) (jc : am_mul Q e o j c t)
    (old : BYwDebt Q e o J k L u b x) (debt : BYwDebt Q e o J k L u m z)
    (xc : IntrinsicSum Q x c y) : Within Q e o y z := by
  obtain ⟨d,_,pp⟩ := cd_mul w hp.1 hp.1
  obtain ⟨s,hs,js⟩ := cd_trans w jl ⟨k,hk,aq_comm w kL (cd_axis w hL)⟩
  have nj : ¬ SameRow Q j o := fun jo => read_no_back w gt
    ⟨J,hJ,an_swap w ((rc_add_zero w jo).mpr am_refl)⟩
  have hc := count_move w hs ((am_cancel w nj js jc).mpr am_refl)
  have low : BYwFee Q e o J k L b p o :=
    ⟨j,d,root,pp,.inr ⟨gt,jl,t,c,o,o,kL,jc,hc,.inr ⟨no,am_refl⟩,
      .inr ⟨fun db => no (cd_trans w ⟨p,hp.1,pp⟩ db),am_refl⟩,
      (rc_add_zero w am_refl).mpr am_refl⟩⟩
  have miss : ¬ CountDvd Q e o d m := by
    rintro ⟨i,hi,di⟩
    obtain ⟨a,_,pi⟩ := cd_mul w hp.1 hi
    have ab := (am_cancel w hp.2.1 (bhc_assoc w pp pi di) pb).mpr am_refl
    exact no ⟨i,hi,am_move w pi am_refl am_refl ab⟩
  have high : BYwFee Q e o J k L m p c :=
    ⟨j,d,root,pp,.inr ⟨gt,jl,t,c,c,o,kL,jc,hc,.inl ⟨⟨b,hb,pb⟩,am_refl⟩,
      .inr ⟨miss,am_refl⟩,(rc_add_zero w am_refl).mpr am_refl⟩⟩
  have bm : CountDvd Q e o b m := ⟨p,hp.1,aq_comm w pb (cd_axis w hb)⟩
  exact byw_scan_gain w (byw_fee_data w hJ hk hL hb)
    (byw_fee_data w hJ hk hL (count_mul w hp.1 hb pb))
    (fun _ _ _ _ _ => byw_fee_le w hJ hL am_refl (fun _ db => cd_trans w db bm))
    hp pu low high (bo_inside w) old debt xc

#print axioms byw_scan_at
#print axioms byw_scan_gain
#print axioms byw_debt_square
#print axioms byw_debt_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
