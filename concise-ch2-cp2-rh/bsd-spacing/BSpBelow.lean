import BSpFloor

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

/-- The signed prefix divided by its common clearing factor is below
    1/k. The same d works for the entire sum, including its unit. -/
def BSpLow (Q : X → X → Prop) (e o : X) (F : X → X → Prop) (k : X) : Prop :=
  ∃ d l s x, rc_count Q e o d ∧ ¬ SameRow Q d o ∧ rc_count Q e o l ∧
    ¬ SameRow Q l o ∧ BACovers Q e o d l ∧ BOScan Q e o (BSpSlice Q e o F l) o d s ∧
    am_mul Q e o k s x ∧ Smaller Q e o x l

def BSpNegative (Q : X → X → Prop) (e o : X) (F : X → X → Prop) : Prop :=
  ∃ d l s, rc_count Q e o d ∧ ¬ SameRow Q d o ∧ rc_count Q e o l ∧
    ¬ SameRow Q l o ∧ BACovers Q e o d l ∧ BOScan Q e o (BSpSlice Q e o F l) o d s ∧
    Smaller Q e o s o

theorem bsp_short (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hn : rc_count Q e o n) (nz : ¬ SameRow Q n o)
    (kk : IntrinsicSum Q k k m) (kt : am_mul Q e o k t l)
    (mv : am_mul Q e o m v x) (nn : am_mul Q e o n n r)
    (xs : Within Q e o x r) (total : BOTotal Q e o (BAOnes Q e) n T)
    (tT : am_mul Q e o t T a) (lv : am_mul Q e o l v b) : ¬ Within Q e o a b := by
  rintro ⟨c,hc,ac⟩
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨D,TT⟩ := plus T T
  have rn := ba_triangle_double w nn total TT
  have hr := count_mul w hn hn nn
  obtain ⟨V,kv,_⟩ := am_total w (ad_axis w kt) v
  have VV := ad_right w grp kk kv kv mv
  have tV := bhc_assoc w (aq_comm w kt (cd_axis w ht)) kv lv
  obtain ⟨u,tD,_⟩ := am_total w (cd_axis w ht) D
  obtain ⟨v',tx,_⟩ := am_total w (cd_axis w ht) x
  obtain ⟨z,_,tr⟩ := cd_mul w ht hr
  obtain ⟨s,cc⟩ := plus c c
  have us := bp_grid w ac ac (ag_distrib w VV tV tV tx) (ag_distrib w TT tT tT tD) cc
  have uz := within_trans w ⟨s,count_add w hc hc cc,us⟩ (be_mono w ht xs tx tr)
  exact read_no_back w ⟨n,hn,nz,rn⟩ (be_order w ht nt (count_add w hr hn rn) hr tD tr uz)

/-- A positive number of later passes forces cancellation to any
    requested accuracy on the upper side of a signed prefix. -/
theorem bsp_low (w : rw_marked Q e o f M D P) (data : BOData Q e o F) (one : F e e)
    (nj : ¬ SameRow Q j o) (fade : BOFades Q e o F j)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o) : BSpLow Q e o F k := by
  obtain ⟨m,kk⟩ := (an_group w).reversible.toProbeSum.total k k
  have nm : ¬ SameRow Q m o := fun mo => nk (ro_proper w
    (roc_nonnegative w hk) (roc_nonnegative w hk) ((ag_rows w am_refl am_refl mo).mp kk)).1
  obtain ⟨n,v,x,r,hn,nz,total,mv,nn,xr⟩ :=
    ba_small w data one nj fade (count_add w hk hk kk) nm
  obtain ⟨t,ht,nt,all⟩ := count_common_multiple w hn
  obtain ⟨l,hl,kt⟩ := cd_mul w hk ht
  have cover : BACovers Q e o n l := fun d hd nd dn =>
    cd_trans w (all d hd nd dn) ⟨k,hk,aq_comm w kt (cd_axis w ht)⟩
  obtain ⟨d,s,hd,nd,dn,scan,i,hi,ni,si⟩ := bsp_below w data ht hn hl cover total
    (fun _ _ _ => bsp_short w ht nt hn nz kk kt mv nn xr)
  obtain ⟨z,ks,_⟩ := am_total w (cd_axis w hk) s
  obtain ⟨b,hb,ki⟩ := cd_mul w hk hi
  exact ⟨d,l,s,z,hd,nd,hl,aq_live w kt nk nt,
    fun a ha na ad => cover a ha na (within_trans w ad dn),scan,ks,
    b,hb,aq_live w ki nk ni,ag_distrib w si ks ki kt⟩

theorem bsp_negative (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (down : BKDown Q e o (BODiv Q e o F) b) : BSpNegative Q e o F := by
  obtain ⟨n,v,p,hn,nz,_,total,hp,np,vp⟩ := down
  obtain ⟨l,hl,nl,cover⟩ := count_common_multiple w hn
  obtain ⟨d,s,hd,nd,dn,scan,neg⟩ := bsp_below w data (show rc_count Q e o o from rc_null am_refl) hn hl cover total
    (fun _ _ _ _ ox lv => by
      obtain ⟨r,hr,lp⟩ := cd_mul w hl hp
      have yr := ag_distrib w vp lv lp (am_zero_right w (cd_axis w hl))
      intro xy
      exact read_no_back w ⟨r,hr,aq_live w lp nl np,yr⟩ (within_trans w
        ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr
          (am_rev ((am_zero w ox).mpr (.inl am_refl)))⟩ xy))
  exact ⟨d,l,s,hd,nd,hl,nl,fun a ha na ad => cover a ha na (within_trans w ad dn),scan,neg⟩

/-- If there are at least two passes left, some signed prefix
    actually crosses zero. The conclusion includes its unit term. -/
theorem bsp_deeper (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (unit : F e e) (nj : ¬ SameRow Q j o)
    (ne : ¬ SameRow Q j e) (fade : BOFades Q e o F j) : BSpNegative Q e o F := by
  have first := bo_repeat_data w data
  obtain ⟨G,path,thin⟩ := fade
  refine bo_last path (fun i H => (¬ SameRow Q i o) → (¬ SameRow Q i e) →
      BOThin Q e o H → BSpNegative Q e o F)
    (fun _ io ni _ _ => (ni io).elim) ?_ nj ne thin
  intro i r _ prev ir _ re last
  refine bo_last prev (fun a R => IntrinsicSum Q a e r → BOThin Q e o (BODiv Q e o R) →
    BSpNegative Q e o F) ?_ ?_ ir last
  · intro _ ao ar _
    exact (re (am_rev ((rc_add_zero w ao).mp (an_swap w ar)))).elim
  intro a b R short ab _ small
  have move : BORepeat Q e o (BODiv Q e o F) a (BODiv Q e o R) :=
    short (fun k S => BORepeat Q e o (BODiv Q e o F) k (BODiv Q e o S))
      (fun _ zo => bo_begin zo) (fun _ _ _ h step => bo_more h step)
  have src := (bo_layer w first move).2
  obtain ⟨_,neg⟩ := bk_sign w src (bk_cancel w src (bk_unit w unit (bo_more short ab)) small)
  exact bsp_negative w data (bk_earlier w first move neg)

#print axioms BSpLow
#print axioms BSpNegative
#print axioms bsp_short
#print axioms bsp_low
#print axioms bsp_negative
#print axioms bsp_deeper
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
