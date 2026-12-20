import AbcGroupHeight

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d s v z : X}

/-- The powers of two successive counts straddle the target.
    The upper power may meet the target exactly. -/
def AbcRadix (Q : X → X → Prop) (e o d c b : X) : Prop :=
  rc_count Q e o b ∧ Smaller Q e o e b ∧
    ∃ a x y, rc_count Q e o a ∧ IntrinsicSum Q a e b ∧
      rpow_at Q e o a d x ∧ rpow_at Q e o b d y ∧ Smaller Q e o x c ∧ Within Q e o c y

theorem abc_radix_bound (w : rw_marked Q e o f M D P)
    (nd : ¬ SameRow Q d o) (hc : rc_count Q e o c) (nc : ¬ SameRow Q c o)
    (cz : rpow_at Q e o c d z) : Within Q e o c z := by
  obtain ⟨j,hj,jd⟩ := (rc_cases (rpow_count cz)).resolve_left nd
  obtain ⟨r,cr,hr,_⟩ := abc_power w hc nc hj
  exact divisor_within w hc (abc_power_live w hc nc cz) ⟨r,hr,(rpow_step w cr jd).mp cz⟩

/-- Start at c, which divides its positive power. Descend by one
    whenever the preceding power still reaches c. -/
theorem abc_radix_exists (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (hc : rc_count Q e o c) (ec : Smaller Q e o e c) :
    ∃ b, AbcRadix Q e o d c b := by
  have nc : ¬ SameRow Q c o := by
    obtain ⟨t,ht,_,et⟩ := ec
    exact roc_live w ht (an_swap w et)
  obtain ⟨z,cz,_⟩ := abc_power w hc nc hd
  have ed : rpow_at Q e o e d e :=
    hd (fun a => rpow_at Q e o e a e)
      (fun _ ao => rpow_null am_unit ao am_refl)
      (fun _ _ prev step => rpow_succ prev step am_one_left)
  refine row_count_descent w (fun b => ∀ y, rpow_at Q e o b d y → Within Q e o c y →
    ∃ s, AbcRadix Q e o d c s) ?_ hc z cz (abc_radix_bound w nd hc nc cz)
  intro b hb ih y by' cy
  have eb := (abc_order w hb (count_one w)).resolve_left
    (fun be => read_no_back w ec
      (within_trans w cy (abc_power_mono w hb (count_one w) be by' ed)))
  obtain ⟨a,ha,na,ea⟩ := eb
  have ab := an_swap w ea
  obtain ⟨x,ax,hx,_,_⟩ := abc_power w ha na hd
  rcases abc_order w hc hx with cx|xc
  · exact ih a ha ⟨e,count_one w,am_one_live w,ab⟩ x ax cx
  exact ⟨b,hb,⟨a,ha,na,ea⟩,a,x,y,ha,ab,ax,by',xc,cy⟩

theorem abc_radix_previous (w : rw_marked Q e o f M D P)
    (ab : IntrinsicSum Q a e b) (sb : Smaller Q e o s b) : Within Q e o s a := by
  obtain ⟨g,hg,ng,sg⟩ := sb
  obtain ⟨k,hk,kg⟩ := (rc_cases hg).resolve_left ng
  obtain ⟨t,sk⟩ := (an_group w).reversible.toProbeSum.total s k
  have ta := rc_injective w ((rc_add_step w kg sk).mp sg) ab am_refl
  exact ⟨k,hk,(ag_rows w am_refl am_refl ta).mp sk⟩

/-- A test count reaches the selected base exactly when its power
    reaches the target. Any smaller count lies below or at the predecessor. -/
theorem abc_radix_iff (w : rw_marked Q e o f M D P)
    (base : AbcRadix Q e o d c b) (hs : rc_count Q e o s) (sv : rpow_at Q e o s d v) :
    Within Q e o b s ↔ Within Q e o c v := by
  obtain ⟨hb,_,a,x,y,ha,ab,ax,by',xc,cy⟩ := base
  refine ⟨fun bs => within_trans w cy (abc_power_mono w hb hs bs by' sv),?_⟩
  intro cv
  apply (abc_order w hb hs).resolve_right
  intro sb
  exact read_no_back w xc
    (within_trans w cv (abc_power_mono w hs ha (abc_radix_previous w ab sb) sv ax))

theorem abc_radix_unique (w : rw_marked Q e o f M D P)
    (b1 : AbcRadix Q e o d c b) (b2 : AbcRadix Q e o d c s) : SameRow Q b s := by
  have le {i j : X} (p : AbcRadix Q e o d c i) (q : AbcRadix Q e o d c j) :
      Within Q e o i j := by
    obtain ⟨hj,_,_,_,_,_,_,_,jv,_,cv⟩ := q
    exact (abc_radix_iff w p hj jv).mpr cv
  exact count_bound_antisymm w (le b1 b2) (le b2 b1)

/-- One base places the target between two consecutive powers. -/
def AbcScale (Q : X → X → Prop) (e o d c b : X) : Prop :=
  rc_count Q e o b ∧ Smaller Q e o e b ∧
    ∃ x y, rpow_at Q e o b d x ∧ am_mul Q e o b x y ∧ Within Q e o x c ∧ Within Q e o c y

/-- Above the dth power of m = 2^d, the predecessor b of the
    selected base is at least m. Replacing b+1 by 2b therefore
    costs at most one extra factor b after taking the dth power. -/
theorem abc_scale (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) :
    ∃ h, rc_count Q e o h ∧ (¬ SameRow Q h o) ∧
      ∀ c, rc_count Q e o c → Smaller Q e o h c → ∃ b, AbcScale Q e o d c b := by
  obtain ⟨t,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have ht := rc_succ (count_one w) two
  have nt := roc_live w (count_one w) two
  have et : Smaller Q e o e t := ⟨e,count_one w,am_one_live w,two⟩
  obtain ⟨m,tm,hm,nm,_⟩ := abc_power w ht nt hd
  obtain ⟨h,mh,hh,nh,_⟩ := abc_power w hm nm hd
  have low := abc_radix_bound w nd ht nt tm
  obtain ⟨j,hj,jh⟩ := (rc_cases hh).resolve_left nh
  have eh : Within Q e o e h := ⟨j,hj,an_swap w jh⟩
  refine ⟨h,hh,nh,?_⟩
  intro c hc lt
  have ec := (abc_order w hc (count_one w)).resolve_left
    (fun ce => read_no_back w lt (within_trans w ce eh))
  obtain ⟨u,rad⟩ := abc_radix_exists w hd nd hc ec
  have mu := (abc_order w rad.1 hm).resolve_left
    (fun um => read_no_back w lt ((abc_radix_iff w rad hm mh).mp um))
  obtain ⟨hu,_,b,x,y,hb,bu,bx,uy,xc,cy⟩ := rad
  have mb := abc_radix_previous w bu mu
  have eb := (abc_order w hb (count_one w)).resolve_left
    (fun be => read_no_back w et (within_trans w low (within_trans w mb be)))
  obtain ⟨r,hr,tr⟩ := cd_mul w ht hb
  have bb := ad_right w (an_group w) two am_one_left am_one_left tr
  have ur : Within Q e o u r := by
    obtain ⟨g,hg,_,eg⟩ := eb
    exact ⟨g,hg,an_swap w (az_rotate w (an_swap w eg) (an_swap w bu) bb)⟩
  have hx := abc_power_count w hb bx
  obtain ⟨p,_,mp⟩ := cd_mul w hm hx
  obtain ⟨q,_,bq⟩ := cd_mul w hb hx
  have yp := abc_power_mono w hu hr ur uy ((rpow_product w tr tm bx).mpr mp)
  have pq := abc_mul_mono w hm hx mb (abc_within_self w x) mp bq
  obtain ⟨k,hk,_,xk⟩ := xc
  exact ⟨b,hb,eb,x,q,bx,bq,⟨k,hk,xk⟩,within_trans w cy (within_trans w yp pq)⟩

#print axioms AbcRadix
#print axioms abc_radix_bound
#print axioms abc_radix_exists
#print axioms abc_radix_previous
#print axioms abc_radix_iff
#print axioms abc_radix_unique
#print axioms AbcScale
#print axioms abc_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
