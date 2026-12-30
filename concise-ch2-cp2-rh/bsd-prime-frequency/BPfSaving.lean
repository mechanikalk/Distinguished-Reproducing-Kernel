import BPfHit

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

/-- A nonblank divisor scan has actually encountered an eligible prime. -/
theorem bpf_save_prime (w : rw_marked Q e o f M D P)
    (read : BODiv Q e o (BPgUnit Q e o t) n x) :
    SameRow Q x o ∨ ∃ p, CountPrime Q e o p ∧ ¬ CountDvd Q e o p t ∧
      CountDvd Q e o p n := by
  refine read (fun _ a => SameRow Q a o ∨ ∃ p, CountPrime Q e o p ∧
    ¬ CountDvd Q e o p t ∧ CountDvd Q e o p n) (fun _ _ _ ao => .inl ao) ?_
  intro i j a b _ old _ step
  rcases old with ao|hit
  · rcases step with ⟨jn,u,entry,au⟩|⟨_,ab⟩
    · rcases entry with ⟨⟨hp,pt⟩,_⟩|⟨_,uo⟩
      · exact .inr ⟨j,hp,pt,jn⟩
      exact .inl (am_trans (am_rev ((rc_add_zero w uo).mp au)) ao)
    exact .inl (am_trans (am_rev ab) ao)
  exact .inr hit

/-- For a count x of eligible prime divisors, (d+x)|F(n)| ≤ d c n.
    Removing the full power lowers x by one. The fixed linear bound
    contributes c only on the cofactor, once for the entire descent. -/
theorem bpf_save_total (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (fac : BBFactors Q e o F)
    (hc : rc_count Q e o c) (linear : BGrLinear Q e o c F)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (ds : IntrinsicSum Q d e s)
    (ht : rc_count Q e o t)
    (save : ∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p t →
      ∀ i m a u l, rpow_at Q e o p i m → ¬ SameRow Q i o →
        F m a → am_mul Q e o s a u → am_mul Q e o d m l → Box Q e o u l)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (read : BODiv Q e o (BPgUnit Q e o t) n x)
    (dx : IntrinsicSum Q d x k) (ny : F n y)
    (ky : am_mul Q e o k y z) (cn : am_mul Q e o c n N)
    (dn : am_mul Q e o d N r) : Box Q e o z r := by
  refine row_count_descent w (fun n => ∀ x k y z N r, ¬ SameRow Q n o →
    BODiv Q e o (BPgUnit Q e o t) n x → IntrinsicSum Q d x k → F n y →
    am_mul Q e o k y z → am_mul Q e o c n N → am_mul Q e o d N r → Box Q e o z r) ?_
    hn x k y z N r nn read dx ny ky cn dn
  intro n hn ih x k y z N r nn read dx ny ky cn dn
  rcases bpf_save_prime w read with xo|⟨p,hp,pt,pn⟩
  · have dk := (rc_add_zero w xo).mp dx
    exact bq_box_mul w (be_self w hd) (linear n y N hn nn ny cn)
      (am_move w ky (am_rev dk) am_refl am_refl) dn
  obtain ⟨i,m,q,block⟩ := bx_block_exists w hn nn hp pn
  obtain ⟨hm,nm,_,_,_,_,_,qn⟩ := bx_block_info w block
  have hq := block.2.2.2.1
  have pq := block.2.2.2.2.1
  have nq := fun qo => pq (cd_zero w hp.1 qo)
  obtain ⟨g,prev⟩ := (bo_repeat_data w (bpg_unit w ht)).1 q hq nq
  have hg := bsz_div_scan (G:=BPgUnit Q e o t) w (bpg_pos w) prev
  have cx := (bpf_block w ht block prev read).1 pt
  obtain ⟨_,ni,pow,_,_,mq⟩ := block
  obtain ⟨j,dj⟩ := (an_group w).reversible.toProbeSum.total d g
  have hj := count_add w hd hg dj
  obtain ⟨a,ma⟩ := data.1 m hm nm
  obtain ⟨b,qb⟩ := data.1 q hq nq
  obtain ⟨u,sa,_⟩ := am_total w (cd_axis w (rc_succ hd ds)) a
  obtain ⟨v,jb,_⟩ := am_total w (cd_axis w hj) b
  obtain ⟨l,_,dm⟩ := cd_mul w hd hm
  obtain ⟨Q',hQ,cq⟩ := cd_mul w hc hq
  obtain ⟨t',_,dq⟩ := cd_mul w hd hQ
  exact bcv_lift_product w hd nd ds hj ⟨g,hg,dj⟩ (defect_assoc w dj cx dx)
    (count_mul w hc hn cn) (data.2.1 n y hn nn ny) (packet_commute w cq mq cn)
    (fac p i m q n a b y hp pow hq pq mq ma qb ny)
    sa jb dm dq (save p hp pt i m a u l pow ni ma sa dm)
    (ih q hq qn g j b v Q' t' nq prev dj qb jb cq dq) ky dn

/-- At any fixed depth the observed number of distinct eligible prime
    divisors times the magnitude is bounded by a fixed multiple of the index. -/
theorem bpf_saving (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
    ∃ c d t, rc_count Q e o c ∧ ¬ SameRow Q c o ∧ rc_count Q e o d ∧ ¬ SameRow Q d o ∧
      rc_count Q e o t ∧ ¬ SameRow Q t o ∧ BGrLinear Q e o c G ∧
      ∀ a x y u b v, rc_count Q e o a → ¬ SameRow Q a o →
        BODiv Q e o (BPgUnit Q e o t) a x → BSmSize Q e o G a y →
        am_mul Q e o x y u → am_mul Q e o c a b → am_mul Q e o d b v → Within Q e o u v := by
  have hh := ((bu_mask w hA hB).2 h mask).1
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  obtain ⟨c,hc,nc,linear⟩ := bcv_linear w hA hB mask nh path
  obtain ⟨d,s,hd,nd,ds,t,ht,nt,save⟩ := bwn_shift_saving w hA hB mask nh path
  refine ⟨c,d,t,hc,nc,hd,nd,ht,nt,linear,?_⟩
  intro a x y u b v ha na read size xy ca db
  have hx := bsz_div_scan (G:=BPgUnit Q e o t) w (bpg_pos w) read
  obtain ⟨k,dx⟩ := (an_group w).reversible.toProbeSum.total d x
  have hk := count_add w hd hx dx
  refine bk_upper w (bsm_charge w hx size xy ?_)
  intro p z ap xp
  obtain ⟨r,kp,_⟩ := am_total w (cd_axis w hk) p
  exact bgb_shrink w hx hk (data.2.1 a p ha na ap) xp kp ⟨d,hd,an_swap w dx⟩
    (bpf_save_total w data (bsp_factor w hA hB hh path) hc linear
      hd nd ds ht save ha na read dx ap kp ca db)

#print axioms bpf_save_prime
#print axioms bpf_save_total
#print axioms bpf_saving
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
