import BClWitness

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

/-- The growth comparison passes through the same multiplier. -/
theorem bcl_rise (w : rw_marked Q e o f M D P)
    (hq : rc_count Q e o q) (hk : rc_count Q e o k)
    (ab : Within Q e o a b) (qa : am_mul Q e o q a u)
    (kx : am_mul Q e o k x b) (ky : am_mul Q e o k y z)
    (qx : am_mul Q e o q x v) (vy : Within Q e o v y) : Within Q e o u z := by
  obtain ⟨r,qb,_⟩ := am_total w (cd_axis w hq) b
  exact within_trans w (be_mono w hq ab qa qb)
    (be_mono w hk vy (packet_commute w qx kx qb) ky)

/-- Start at a large first sum. As long as its growth exceeds d²,
    retain both a linear and a quadratic lower comparison. The latter
    contradicts the actual first-sum test. -/
theorem bcl_stop (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (pos : ∀ i a, rc_count Q e o i → ¬ SameRow Q i o → G i a → rc_count Q e o a)
    (small : BCrSmall Q e o G) (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o)
    (hd : rc_count Q e o d) (two : IntrinsicSum Q e e p) (pd : Within Q e o p d)
    (dd : am_mul Q e o d d q) (ha : rc_count Q e o a) (na : ¬ SameRow Q a o)
    (ba : Within Q e o b a) (first : BOScan Q e o G o a u)
    (ku : am_mul Q e o k u v) (av : Within Q e o a v) :
    ∃ n m x y z v, rc_count Q e o n ∧ ¬ SameRow Q n o ∧ Within Q e o b n ∧
      am_mul Q e o d n m ∧ BOScan Q e o G o n x ∧ BOScan Q e o G o m y ∧
      am_mul Q e o k x z ∧ Within Q e o n z ∧ am_mul Q e o q x v ∧ Within Q e o y v := by
  have hq := count_mul w hd hd dd
  have hp := rc_succ (count_one w) two
  have nd : ¬ SameRow Q d o := by
    obtain ⟨z,hz,pz⟩ := pd
    intro do'
    exact ri_two_live w two (ro_proper w (roc_nonnegative w hp) (roc_nonnegative w hz)
      ((ag_rows w am_refl am_refl do').mp pz)).1
  obtain ⟨l,hl,ak⟩ := cd_mul w ha hk
  obtain ⟨f',hf,pl⟩ := cd_mul w hp hl
  obtain ⟨c,hc,bound⟩ := small f' hf (aq_live w pl (ri_two_live w two) (aq_live w ak na nk))
  let Stop := ∃ n m x y z v, rc_count Q e o n ∧ ¬ SameRow Q n o ∧ Within Q e o b n ∧
      am_mul Q e o d n m ∧ BOScan Q e o G o n x ∧ BOScan Q e o G o m y ∧
      am_mul Q e o k x z ∧ Within Q e o n z ∧ am_mul Q e o q x v ∧ Within Q e o y v
  let Run := fun j => ∃ n x z r s, rc_count Q e o n ∧ ¬ SameRow Q n o ∧ Within Q e o b n ∧
    Within Q e o j n ∧ BOScan Q e o G o n x ∧ am_mul Q e o k x z ∧ Within Q e o n z ∧
    am_mul Q e o n n r ∧ am_mul Q e o l x s ∧ Within Q e o r s
  have walk : Stop ∨ Run c := by
    refine rc_induct hc (fun j => Stop ∨ Run j) ?_ ?_
    · intro j jo
      obtain ⟨r,_,aa⟩ := cd_mul w ha ha
      obtain ⟨s,as',_⟩ := am_total w (cd_axis w ha) v
      exact .inr ⟨a,u,v,r,s,ha,na,ba,⟨a,ha,an_swap w ((rc_add_zero w jo).mpr am_refl)⟩,
        first,ku,av,aa,am_compose w ak ku as',be_mono w ha av aa as'⟩
    intro j i hj prev ji
    rcases prev with stop|⟨n,x,z,r,s,hn,nn,bn,jn,read,kx,nz,sq,lx,rs⟩
    · exact .inl stop
    obtain ⟨m,hm,dn⟩ := cd_mul w hd hn
    obtain ⟨y,more⟩ := bo_exists w data (rc_null am_refl) hm
    have hx := (biv_seen w read (fun _ _ hi ni _ => pos _ _ hi ni)).1
    have hy := (biv_seen w more (fun _ _ hi ni _ => pos _ _ hi ni)).1
    obtain ⟨v',hv,qx⟩ := cd_mul w hq hx
    obtain ⟨g,hg,yg|vg⟩ := rc_distance w hy hv
    · exact .inl ⟨n,m,x,y,z,v',hn,nn,bn,dn,read,more,kx,nz,qx,g,hg,yg⟩
    have vy : Within Q e o v' y := ⟨g,hg,vg⟩
    obtain ⟨j',double⟩ := (an_group w).reversible.toProbeSum.total n n
    have jm := be_mono w hn pd (aq_comm w ((ri_double w two).mpr double) (cd_axis w hn))
      (aq_comm w dn (cd_axis w hn))
    have nm := within_trans w (show Within Q e o n j' from ⟨n,hn,double⟩) jm
    obtain ⟨h',_,ky⟩ := cd_mul w hk hy
    obtain ⟨g',_,ly⟩ := cd_mul w hl hy
    obtain ⟨t,_,qr⟩ := cd_mul w hq (count_mul w hn hn sq)
    obtain ⟨a',_,qn⟩ := cd_mul w hq hn
    have ma := be_mono w hn (count_square_bound w hd dd)
      (aq_comm w dn (cd_axis w hn)) (aq_comm w qn (cd_axis w hn))
    exact .inr ⟨m,y,h',t,g',hm,aq_live w dn nd nn,within_trans w bn nm,
      within_trans w (bds_harmonic_add w jn (be_pos w hn nn) ji double) jm,more,ky,
      within_trans w ma (bcl_rise w hq hk nz qn kx ky qx vy),
      rr_square_product w dd sq dn qr,ly,bcl_rise w hq hl rs qr lx ly qx vy⟩
  rcases walk with stop|⟨n,x,z,r,s,hn,nn,_,cn,read,_,_,sq,lx,rs⟩
  · exact stop
  obtain ⟨u',fx,_⟩ := am_total w (cd_axis w hf) x
  obtain ⟨t,rr⟩ := (an_group w).reversible.toProbeSum.total r r
  have tu := be_mono w hp rs ((ri_double w two).mpr rr) (bhc_assoc w pl lx fx)
  exact (read_no_back w ⟨r,count_mul w hn hn sq,aq_live w sq nn nn,rr⟩
    (within_trans w tu (bk_upper w (bound n x u' r hn nn cn read fx sq)))).elim

#print axioms bcl_rise
#print axioms bcl_stop
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
