import BPyBand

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

/-- If t² ≤ p and 2p ≤ tv, then the two terms t²y and ptx
    each fit under py when tx ≤ y. The masked reading s in
    z + px = s + vy is a count, so the next pair satisfies ty ≤ z. -/
theorem bpy_large_next (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (tt : am_mul Q e o t t d) (dp : Within Q e o d p)
    (tv : am_mul Q e o t v u) (gap : ∃ a, IntrinsicSum Q p p a ∧ Within Q e o a u)
    (hy : rc_count Q e o y) (hz : rc_count Q e o z) (hs : rc_count Q e o s)
    (eq : BEEq Q e o p v z y x s)
    (tx : am_mul Q e o t x a) (ay : Within Q e o a y)
    (ty : am_mul Q e o t y b) : Within Q e o b z := by
  obtain ⟨l,m,n,px,vy,zl,sm⟩ := eq
  obtain ⟨c,pp,cu⟩ := gap
  obtain ⟨j,_,py⟩ := cd_mul w hp hy
  obtain ⟨k,_,cy⟩ := cd_mul w (count_add w hp hp pp) hy
  obtain ⟨g,tb,_⟩ := am_total w (cd_axis w ht) b
  obtain ⟨q,pa,_⟩ := am_total w (cd_axis w hp) a
  obtain ⟨r,tm,_⟩ := am_total w (cd_axis w ht) m
  obtain ⟨i,tn,_⟩ := am_total w (cd_axis w ht) n
  obtain ⟨f',_,tz⟩ := cd_mul w ht hz
  obtain ⟨h',gq⟩ := (an_group w).reversible.toProbeSum.total g q
  have ry := cd_axis w hy
  have gj := be_mono w hy dp (aq_comm w (am_compose w tt ty tb) ry) (aq_comm w py ry)
  have qj := be_mono w hp ay pa py
  have hk := bds_harmonic_add w gj qj gq (ad_right w (an_group w) pp py py cy)
  have kr := be_mono w hy cu (aq_comm w cy ry) (aq_comm w (am_compose w tv vy tm) ry)
  have ri := be_mono w ht ⟨s,hs,an_swap w sm⟩ tm tn
  have fq := ag_distrib w zl tz (packet_commute w px tx pa) tn
  exact be_order w ht nt (count_mul w ht hy ty) hz tb tz
    (be_skip w gq fq (within_trans w hk (within_trans w kr ri)))

/-- A nonnegative column at a retained prime with 2p ≤ tv has no zero
    powers when 0 < t and t² ≤ p. Carry the growth comparison with
    the preceding power at the same depth throughout the induction. -/
theorem bpy_large (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (fp : BUCoeff Q e o A B h p v) (hr : CountPrime Q e o r) (cut : CountDvd Q e o r h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (tt : am_mul Q e o t t d) (dp : Within Q e o d p)
    (tv : am_mul Q e o t v u) (gap : ∃ a, IntrinsicSum Q p p a ∧ Within Q e o a u)
    (pos : ∀ k a x, rpow_at Q e o p k a → G a x → rc_count Q e o x) :
    ∀ k a x, rpow_at Q e o p k a → G a x → rc_count Q e o x ∧ ¬ SameRow Q x o := by
  have src := (bu_reading w hA hB mask).1
  obtain ⟨hi,data⟩ := bo_layer w src path
  have unit : BUCoeff Q e o A B h e e := bu_start am_refl am_refl
  have one := bk_unit w unit path
  obtain ⟨q,_,pp⟩ := cd_mul w hp.1 hp.1
  obtain ⟨l,hl,rr⟩ := cd_mul w hr.1 hr.1
  intro k a x pow ax
  refine ⟨pos k a x pow ax,?_⟩
  refine (rpow_induct pow (fun _ a => ∀ x, G a x → (¬ SameRow Q x o) ∧
    ∀ m y b, am_mul Q e o p a m → G m y → am_mul Q e o t x b → Within Q e o b y)
    ?_ ?_ x ax).1
  · intro _ a _ ae x ax
    have ex := data.2.2 e a e x (count_one w) (am_one_live w) (am_rev ae) one ax
    refine ⟨fun xo => am_one_live w (am_trans ex xo),?_⟩
    intro m y b pm my tx
    have mp := am_congr w pm (am_one_right w (cd_axis w hp.1)) am_refl ae
    have bt := am_congr w tx (am_one_right w (cd_axis w ht)) am_refl (am_rev ex)
    obtain ⟨z,pz⟩ := data.1 p hp.1 hp.2.1
    have zy := data.2.2 p m z y hp.1 hp.2.1 (am_rev mp) pz my
    have hy := count_move w (pos e p z (rpow_one w (cd_axis w hp.1)) pz) zy
    have vi := (ag_rows w am_refl am_refl zy).mp (bo_prime w src unit path hp fp pz)
    obtain ⟨c,pc,cu⟩ := gap
    obtain ⟨g,_,ty⟩ := cd_mul w ht hy
    have du := within_trans w dp (within_trans w ⟨p,hp.1,pc⟩ cu)
    exact be_order w ht nt (count_move w ht (am_rev bt)) hy
      (am_move w tt am_refl (am_rev bt) am_refl) ty
      (within_trans w du (be_mono w ht ⟨i,hi,vi⟩ tv ty))
  intro k j a m pa ih kj pm y my
  obtain ⟨x,ax⟩ := data.1 a (bmo_count w hp.1 pa) (bmo_live w hp.2.1 pa)
  have hx := pos k a x pa ax
  have hy := pos j m y (rpow_succ pa kj pm) my
  obtain ⟨b,hb,tx⟩ := cd_mul w ht hx
  obtain ⟨nx,next⟩ := ih x ax
  have by' := next m y b pm my tx
  constructor
  · intro yo
    obtain ⟨c,hc,bc⟩ := by'
    exact aq_live w tx nt nx (ro_proper w (roc_nonnegative w hb) (roc_nonnegative w hc)
      ((ag_rows w am_refl am_refl yo).mp bc)).1
  intro c z g mc cz ty
  obtain ⟨n,jn⟩ := (an_group w).reversible.toProbeSum.total j e
  have hz := pos n c z (rpow_succ (rpow_succ pa kj pm) jn mc) cz
  obtain ⟨a',ra,ha⟩ := bmo_pow w hr.1 (rpow_count pa)
  have na := bmo_live w hr.2.1 ra
  obtain ⟨m',hm,rm⟩ := cd_mul w hr.1 ha
  obtain ⟨c',hc,lc⟩ := cd_mul w hl ha
  obtain ⟨y',my'⟩ := data.1 m' hm (aq_live w rm hr.2.1 na)
  obtain ⟨s,cs⟩ := data.1 c' hc (aq_live w lc (aq_live w rr hr.2.1 hr.2.1) na)
  have hs := (bpy_column w hA hB mask hr cut path (rpow_succ ra kj rm)
    (bhc_assoc w rr rm lc) my' cs).2.1
  have eq := bpy_full w hA hB mask hp keep fp hr cut pp rr path pa ra
    (am_compose w pp pm mc) lc pm ax my cz cs
  exact bpy_large_next w hp.1 ht nt tt dp tv gap hy hz hs eq tx by' ty

#print axioms bpy_large_next
#print axioms bpy_large
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
