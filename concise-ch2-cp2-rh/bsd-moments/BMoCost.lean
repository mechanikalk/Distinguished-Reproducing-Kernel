import BMoAt
import BMoStep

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

/-- A scan of the retained spacings counts at most its endpoint. -/
theorem bmo_hits (w : rw_marked Q e o f M D P)
    (read : BOScan Q e o (BSpRough Q e o t (BAOnes Q e)) o n x) :
    rc_count Q e o x ∧ Within Q e o x n := by
  refine read (fun i a => rc_count Q e o a ∧ Within Q e o a i) ?_ ?_
  · intro i a io ao
    exact ⟨rc_null ao,o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_trans ao (am_rev io))⟩
  intro i j a b hi ih ij step
  obtain ⟨_,s,hit,as'⟩ := step.resolve_right (fun no => no.1 (cd_zero w (rc_succ hi ij) am_refl))
  have hs : rc_count Q e o s ∧ Within Q e o s e := by
    rcases hit with ⟨_,so⟩|⟨_,se⟩
    · exact ⟨rc_null so,e,count_one w,an_swap w ((rc_add_zero w so).mpr am_refl)⟩
    exact ⟨count_move w (count_one w) (am_rev se),o,rc_null am_refl,(rc_add_zero w am_refl).mpr se⟩
  exact ⟨count_add w ih.1 hs.1 as',bds_harmonic_add w ih.2 hs.2 as' ij⟩

/-- The first spacing belongs to the retained count, but incurs no
    charge because the original total has been set aside. -/
theorem bmo_charge (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hj : Whole Q e o j) (hc : rc_count Q e o c)
    (hl : rc_count Q e o l) (lk : IntrinsicSum Q l e k) (sum : IntrinsicSum Q l k b)
    (hr : rc_count Q e o r) (hn : rc_count Q e o n) (cover : BACovers Q e o r t)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) (keep : BSpAvoid Q e o t m)
    (term : BLRest Q e o F (BSpRough Q e o t (BAOnes Q e)) n m v)
    (jv : am_mul Q e o j v x) (np : rpow_at Q e o n b p) (cp : am_mul Q e o c p h) :
    BMoHigh Q e o F r n j c k b ∨ BMoCharge Q e o l k m x h := by
  rcases term with ⟨_,vo⟩|⟨ne,a,u,ma,read,au⟩
  · obtain ⟨d,md,hd⟩ := bmo_pow w hm hl
    have hh := count_mul w hc (bmo_count w hn np) cp
    exact .inr ⟨o,d,o,o,rc_null am_refl,
      ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr ((am_zero w jv).mpr (.inr vo))⟩,
      md,bmo_zero w hl lk,am_zero_right w (cd_axis w hd),
      h,hh,((an_group w).reversible.toProbeSum.zero (ra_origin w) h).1⟩
  have ae := (ma.resolve_left (fun no => no.1 keep)).2
  have vu := am_congr w au am_one_left ae am_refl
  exact bmo_at w data hj hc hl lk sum hr hn hm nm (bds_beyond w hr cover hm nm ne keep)
    read (am_move w jv am_refl vu am_refl) np cp

/-- Over the actual retained spacings, either an earlier input has
    broken the power bound, or the k-th power of a majorant for the
    signed rest costs at most the hit count times k^k c n^b. -/
theorem bmo_cost (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hj : Whole Q e o j) (hc : rc_count Q e o c)
    (hl : rc_count Q e o l) (lk : IntrinsicSum Q l e k) (sum : IntrinsicSum Q l k b)
    (hr : rc_count Q e o r) (hn : rc_count Q e o n)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) (cover : BACovers Q e o r t)
    (rest : BOScan Q e o (BLRest Q e o F (BSpRough Q e o t (BAOnes Q e)) n) o i u)
    (cnt : BOScan Q e o (BSpRough Q e o t (BAOnes Q e)) o i v)
    (np : rpow_at Q e o n b p) (cp : am_mul Q e o c p h)
    (kg : rpow_at Q e o k k g) (gh : am_mul Q e o g h d)
    (ju : am_mul Q e o j u x) (vd : am_mul Q e o v d y) :
    BMoHigh Q e o F r n j c k b ∨ BMoCap Q e o k x y := by
  have rough := bsp_rough_data w (ba_ones w) ht nt
  have aj := am_star_axis w (whole_real w hj)
  have hk := rc_succ hl lk
  have hh := count_mul w hc (bmo_count w hn np) cp
  have hd := count_mul w (bmo_count w hk kg) hh gh
  refine rest (fun a s => ∀ v x y, BOScan Q e o (BSpRough Q e o t (BAOnes Q e)) o a v →
    am_mul Q e o j s x → am_mul Q e o v d y → BMoHigh Q e o F r n j c k b ∨
      BMoCap Q e o k x y) ?_ ?_ v x y cnt ju vd
  · intro a s ao so v x y read js vdy
    have xo := (am_zero w js).mpr (.inr so)
    have yo := (am_zero w vdy).mpr (.inl (bk_empty w ao read))
    exact .inr ⟨o,o,rc_null am_refl,⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr xo⟩,
      bmo_zero w hl lk,o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev yo)⟩
  intro a m s z ha ih step add v x y read jz vdy
  have hm := rc_succ ha step
  have nm := roc_live w ha step
  obtain ⟨_,f',term,sf⟩ := add.resolve_right (fun no => no.1 (cd_zero w hm am_refl))
  obtain ⟨q,prev⟩ := bo_exists w rough (rc_null am_refl) ha
  obtain ⟨hq,qa⟩ := bmo_hits w prev
  obtain ⟨p',js,_⟩ := am_total w aj s
  obtain ⟨v',_,qd⟩ := cd_mul w hq hd
  rcases ih q p' v' prev js qd with high|⟨S',u',hS,pS,Su,uv⟩
  · exact .inl high
  obtain ⟨L',mL⟩ := rough.1 m hm nm
  have qL := bk_next w rough ha step prev mL read
  rcases mL with ⟨miss,Lo⟩|⟨keep,Le⟩
  · have vo : SameRow Q f' o := by
      rcases term with ⟨_,fo⟩|⟨_,i',_,mi,_,ij⟩
      · exact fo
      exact (am_zero w ij).mpr (.inl (mi.resolve_right (fun yes => miss yes.1)).2)
    have pt := am_congr w jz js am_refl (am_rev ((rc_add_zero w vo).mp sf))
    have vy := am_congr w qd vdy ((rc_add_zero w Lo).mp qL) am_refl
    obtain ⟨i',hi',pi⟩ := pS
    obtain ⟨j',hj',uj⟩ := uv
    exact .inr ⟨S',u',hS,⟨i',hi',(ag_rows w (am_rev pt) am_refl am_refl).mp pi⟩,
      Su,j',hj',(ag_rows w am_refl am_refl vy).mp uj⟩
  obtain ⟨z',jf,_⟩ := am_total w aj f'
  rcases bmo_charge w data hj hc hl lk sum hr hn cover hm nm keep term jf np cp with
    high|⟨X',Y',Z',I',hX,zX,mY,XZ,YZ,cost⟩
  · exact .inl high
  obtain ⟨T',SX⟩ := (an_group w).reversible.toProbeSum.total S' X'
  have hT := count_add w hS hX SX
  obtain ⟨J',TJ,_⟩ := bmo_pow w hT hk
  exact .inr ⟨T',J',hT,bds_harmonic_add w pS zX (ag_distrib w sf js jf jz) SX,TJ,
    bmo_step w hl lk ha step hq qa ((ag_rows w am_refl Le am_refl).mp qL)
      hS hX SX hh kg gh Su qd uv mY XZ YZ cost TJ vdy⟩

#print axioms bmo_hits
#print axioms bmo_charge
#print axioms bmo_cost
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
