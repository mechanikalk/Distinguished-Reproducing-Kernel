import BMvReturn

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

/-- Advance the comparison one prime step using the recurrence
    both on the bare column and on the column through any index. -/
theorem bng_next (w : rw_marked Q e o f M D P) (hv : Whole Q e o v)
    (pv : am_mul Q e o p v r) (px : am_mul Q e o p x m) (ay : am_mul Q e o a y n)
    (zy : IntrinsicSum Q z m n) (av : am_mul Q e o a v q) (wu : IntrinsicSum Q b l q)
    (ly : am_mul Q e o l y c) (vz : am_mul Q e o v z d)
    (old : IntrinsicSum Q t c d) (rx : am_mul Q e o r x i) (by' : am_mul Q e o b y j) :
    IntrinsicSum Q t i j := by
  have grp := an_group w
  have rv := am_star_axis w (whole_real w hv)
  obtain ⟨g,vn,_⟩ := am_total w rv n
  have qy := am_compose w (aq_comm w av rv) ay vn
  obtain ⟨k,vm,_⟩ := am_total w rv m
  have ik := am_congr w rx (am_compose w (aq_comm w pv rv) px vm) am_refl am_refl
  have di := (ag_rows w am_refl (am_rev ik) am_refl).mp (ag_distrib w zy vz vm vn)
  obtain ⟨s,ti⟩ := grp.reversible.toProbeSum.total t i
  have sc := bp_swap w old di ti
  have jc := ad_right w grp wu by' ly qy
  exact (ag_rows w am_refl am_refl (grp.cancel (an_swap w sc) (an_swap w jc) am_refl)).mp ti

/-- For d = p^j the identity holds even when p divides n.
    F(p²dn) + p F(d) F(n) = F(pd) F(pn). -/
theorem bng_ladder (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (pow : rpow_at Q e o p j d) :
    ∀ r s n m k u v x y t l c b, am_mul Q e o p d r → am_mul Q e o p r s →
      rc_count Q e o n → ¬ SameRow Q n o → am_mul Q e o p n m → am_mul Q e o s n k →
      BUCoeff Q e o A B h d u → BUCoeff Q e o A B h r v →
      BUCoeff Q e o A B h n x → BUCoeff Q e o A B h m y → BUCoeff Q e o A B h k t →
      am_mul Q e o p u l → am_mul Q e o l x c → am_mul Q e o v y b → IntrinsicSum Q t c b := by
  have hh := ((bu_mask w hA hB).2 h mask).1
  have law := bu_law w hA hB hh
  have data := (bu_reading w hA hB mask).1
  have rp := cd_axis w hp.1
  obtain ⟨a,fp⟩ := data.1 p hp.1 hp.2.1
  refine rpow_induct pow (fun _ d => ∀ r s n m k u v x y t l c b, am_mul Q e o p d r → am_mul Q e o p r s →
      rc_count Q e o n → ¬ SameRow Q n o → am_mul Q e o p n m → am_mul Q e o s n k →
      BUCoeff Q e o A B h d u → BUCoeff Q e o A B h r v →
      BUCoeff Q e o A B h n x → BUCoeff Q e o A B h m y → BUCoeff Q e o A B h k t →
      am_mul Q e o p u l → am_mul Q e o l x c → am_mul Q e o v y b → IntrinsicSum Q t c b) ?_ ?_
  · intro _ d _ de r s n m k u v x y t l c b dr rs hn _ pn sk du rv nx my kt pu lx vy
    have eu := data.2.2 e d e u (count_one w) (am_one_live w) (am_rev de)
      (bu_start am_refl am_refl) du
    have pr := am_congr w (am_one_right w rp) dr am_refl (am_rev de)
    have av := data.2.2 p r a v hp.1 hp.2.1 pr fp rv
    have pl := am_congr w (am_one_right w rp) pu am_refl eu
    obtain ⟨z,pm,_⟩ := am_total w rp m
    have kz := am_assoc w (am_move w rs am_refl (am_rev pr) am_refl) pn sk pm
    obtain ⟨_,_,px,ay,eq⟩ := be_column_pair w law hp keep fp hn pn
      (am_move w pm am_refl am_refl (am_rev kz)) nx my kt
    exact (ag_rows w am_refl (am_congr w px lx pl am_refl) (am_congr w ay vy av am_refl)).mp eq
  intro j j' d r prev ih _ dr s g n m k v b x y t l c B' rs sg hn nn pn gk rv sb nx my kt pv lx by'
  obtain ⟨hd,nd⟩ := tally_input w ((multiplicity_power w hp prev p).1 am_refl)
  have hr := count_mul w hp.1 hd dr
  have nr := aq_live w dr hp.2.1 nd
  have hm := count_mul w hp.1 hn pn
  have nm := aq_live w pn hp.2.1 nn
  obtain ⟨q,hq,pm⟩ := cd_mul w hp.1 hm
  obtain ⟨z,qz⟩ := data.1 q hq (aq_live w pm hp.2.1 nm)
  obtain ⟨u,du⟩ := data.1 d hd nd
  obtain ⟨_,_,pu,av,bu⟩ := be_column_pair w law hp keep fp hd dr rs du rv sb
  obtain ⟨_,_,px,ay,zy⟩ := be_column_pair w law hp keep fp hn pn pm nx my qz
  have hv := data.2.1 r v hr nr rv
  obtain ⟨_,ly,_⟩ := am_total w (am_star_axis w (whole_real w
    (whole_mul w (.inl hp.1) (data.2.1 d u hd nd du) pu))) y
  obtain ⟨_,vz,_⟩ := am_total w (am_star_axis w (whole_real w hv)) z
  have sg' := aq_comm w sg (cd_axis w (count_mul w hp.1 hr rs))
  obtain ⟨_,sm',_⟩ := am_total w (cd_axis w (count_mul w hp.1 hr rs)) m
  have sm := am_move w sm' am_refl am_refl (am_rev (am_assoc w sg' pn gk sm'))
  exact bng_next w hv pv px ay zy av bu ly vz
    (ih _ _ _ _ _ _ _ _ _ _ _ _ _ dr rs hm nm pm sm du rv my qz kt pu ly vz) lx by'

#print axioms bng_next
#print axioms bng_ladder
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
