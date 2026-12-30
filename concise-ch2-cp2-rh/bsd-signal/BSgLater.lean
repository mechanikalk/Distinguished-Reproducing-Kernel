import BRvReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a j : X} {F G H R U : X → X → Prop}

/-- A fixed signed factor passes through every divisor scan. The
    forward implication also works when the factor is zero. -/
theorem bsg_factor (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F) (out : BOData Q e o G) (ha : Whole Q e o a)
    (scale : ∀ n x y, rc_count Q e o n → ¬ SameRow Q n o →
      F n x → G n y → am_mul Q e o a x y)
    (fade : BOFades Q e o F j) : BOFades Q e o G j := by
  obtain ⟨V,path,thin⟩ := fade
  have lift : BOData Q e o V ∧ ∃ W, BORepeat Q e o G j W ∧
      ∀ n x y, rc_count Q e o n → ¬ SameRow Q n o →
        V n x → W n y → am_mul Q e o a x y := by
    refine path (fun i S => BOData Q e o S ∧ ∃ T, BORepeat Q e o G i T ∧
      ∀ n x y, rc_count Q e o n → ¬ SameRow Q n o →
        S n x → T n y → am_mul Q e o a x y)
      (fun _ io => ⟨src,G,bo_begin io,scale⟩) ?_
    rintro _ _ S ⟨data,T,old,rel⟩ step
    exact ⟨bo_repeat_data w data,_,bo_more old step,fun _ _ _ hn nn =>
      bsl_pass w data (bo_layer w out old).2 (am_star_axis w (whole_real w ha)) rel hn nn⟩
  obtain ⟨data,W,steps,rel⟩ := lift
  exact ⟨W,steps,brv_scale w data (bo_layer w out steps).2 ha rel thin⟩

/-- Carry F + G = H through the very passes witnessing success of F.
    Test the resulting H at this depth and subtract its companion F. -/
theorem bsg_subtract (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F) (rest : BOData Q e o G) (out : BOData Q e o H)
    (add : ∀ n x y z, rc_count Q e o n → ¬ SameRow Q n o →
      F n x → G n y → H n z → IntrinsicSum Q x y z)
    (lo : BOFades Q e o F j) (hi : BOFades Q e o H j) : BOFades Q e o G j := by
  obtain ⟨V,path,thin⟩ := lo
  have lift : BOData Q e o V ∧ ∃ Y Z, BORepeat Q e o G j Y ∧ BORepeat Q e o H j Z ∧
      ∀ n x y z, rc_count Q e o n → ¬ SameRow Q n o →
        V n x → Y n y → Z n z → IntrinsicSum Q x y z := by
    refine path (fun i S => BOData Q e o S ∧
      ∃ T W, BORepeat Q e o G i T ∧ BORepeat Q e o H i W ∧
        ∀ n x y z, rc_count Q e o n → ¬ SameRow Q n o →
          S n x → T n y → W n z → IntrinsicSum Q x y z)
      (fun _ io => ⟨src,G,H,bo_begin io,bo_begin io,add⟩) ?_
    rintro _ _ S ⟨data,T,W,old,full,rel⟩ step
    exact ⟨bo_repeat_data w data,_,_,bo_more old step,bo_more full step,
      fun _ _ _ _ _ _ => bmo_loss_div w data (bo_layer w rest old).2 rel⟩
  obtain ⟨data,Y,Z,steps,full,rel⟩ := lift
  have mid := (bo_layer w rest steps).2
  have dst := (bo_layer w out full).2
  have small := (bo_replace w out out (fun n _ _ hn nn =>
    out.2.2 n n _ _ hn nn am_refl) full am_refl).mp hi
  refine ⟨Y,steps,?_⟩
  intro m hm nm
  obtain ⟨p,two⟩ := (an_group w).reversible.toProbeSum.total e e
  obtain ⟨k,hk,pm⟩ := cd_mul w (rc_succ (count_one w) two) hm
  have nk := aq_live w pm (ri_two_live w two) nm
  refine brv_bound w data dst mid ?_ two hm pm (thin k hk nk) (small k hk nk)
  intro n x z y nx nz ny
  exact .inr (bk_sum (F := BOScan Q e o V o) w (bo_sum_data w mid) (bo_sum_data w dst)
    (fun _ _ _ _ _ _ => bk_sum (F := V) w mid dst rel) nx ny nz)

/-- At a common successful depth, form U minus any signed multiple of R.
    The new row starts at one. The same subtraction holds at each entry
    and at every double total, including when the given depth is zero. -/
theorem bsg_lower (w : rw_marked Q e o f M D P)
    (left : BOData Q e o R) (right : BOData Q e o U)
    (blank : R e o) (one : U e e)
    (lo : BOFades Q e o R j) (hi : BOFades Q e o U j) (ha : Whole Q e o a) :
    ∃ Y, BOData Q e o Y ∧ Y e e ∧ BOFades Q e o Y j ∧
      (∀ n u v y b, rc_count Q e o n → ¬ SameRow Q n o →
        R n u → U n v → Y n y → am_mul Q e o a u b → IntrinsicSum Q b y v) ∧
      ∀ n u v y b, BOTotal Q e o R n u → BOTotal Q e o U n v →
        BOTotal Q e o Y n y → am_mul Q e o a u b → IntrinsicSum Q b y v := by
  let T := fun n b => ∃ u, R n u ∧ am_mul Q e o a u b
  have ra := am_star_axis w (whole_real w ha)
  have src : BOData Q e o T := by
    refine ⟨?_,?_,?_⟩
    · intro n hn nn
      obtain ⟨u,nu⟩ := left.1 n hn nn
      obtain ⟨b,au,_⟩ := am_total w ra u
      exact ⟨b,u,nu,au⟩
    · rintro n b hn nn ⟨u,nu,au⟩
      exact whole_mul w ha (left.2.1 n u hn nn nu) au
    rintro n m b c hn nn nm ⟨u,nu,au⟩ ⟨v,mv,av⟩
    exact am_congr w au av am_refl (left.2.2 n m u v hn nn nm nu mv)
  have scale : ∀ n u b, rc_count Q e o n → ¬ SameRow Q n o →
      R n u → T n b → am_mul Q e o a u b := by
    rintro n u b hn nn nu ⟨v,nv,av⟩
    exact am_move w av am_refl (left.2.2 n n v u hn nn am_refl nv nu) am_refl
  let Y := fun n y => ∃ b v, T n b ∧ U n v ∧ IntrinsicSum Q b y v
  have grp := an_group w
  have rest : BOData Q e o Y := by
    refine ⟨?_,?_,?_⟩
    · intro n hn nn
      obtain ⟨b,nb⟩ := src.1 n hn nn
      obtain ⟨v,nv⟩ := right.1 n hn nn
      obtain ⟨y,by'⟩ := grp.reversible.onto b v
      exact ⟨y,b,v,nb,nv,by'⟩
    · rintro n y hn nn ⟨b,v,nb,nv,by'⟩
      obtain ⟨x,bx⟩ := grp.reversible.onto b o
      exact whole_add w (whole_neg w (src.2.1 n b hn nn nb) bx) (right.2.1 n v hn nn nv)
        (az_rotate w (an_swap w bx) by' (grp.reversible.toProbeSum.zero (ra_origin w) y).1)
    rintro n m y z hn nn nm ⟨b,v,nb,nv,by'⟩ ⟨c,u,mc,mu,cz⟩
    exact grp.cancel ((ag_rows w (src.2.2 n m b c hn nn nm nb mc) am_refl
      (right.2.2 n m v u hn nn nm nv mu)).mp by') cz am_refl
  have add : ∀ n b y v, rc_count Q e o n → ¬ SameRow Q n o →
      T n b → Y n y → U n v → IntrinsicSum Q b y v := by
    rintro n b y v hn nn nb ⟨c,x,nc,nx,cy⟩ nv
    exact (ag_rows w (src.2.2 n n c b hn nn am_refl nc nb) am_refl
      (right.2.2 n n x v hn nn am_refl nx nv)).mp cy
  have unit : Y e e := ⟨o,e,⟨o,blank,am_zero_right w ra⟩,one,
    (grp.reversible.toProbeSum.zero (ra_origin w) e).1⟩
  refine ⟨Y,rest,unit,bsg_subtract w src rest right add (bsg_factor w left src ha scale lo) hi,
    fun n u v y b hn nn nu nv ny au => add n b y v hn nn ⟨u,nu,au⟩ ny nv,?_⟩
  intro n u v y b nu nv ny au
  have hn := nu (fun i _ => rc_count Q e o i) (fun _ _ io _ => rc_null io)
    (fun _ _ _ _ hr _ ri _ => rc_succ hr ri)
  obtain ⟨c,nc⟩ := bo_exists w (bo_sum_data w src) (rc_null am_refl) hn
  have cb := am_congr w (bsl_total w src ra scale nu nc) au am_refl am_refl
  exact (ag_rows w cb am_refl am_refl).mp (bk_sum (F := BOScan Q e o T o) w
    (bo_sum_data w rest) (bo_sum_data w right) (fun _ _ _ _ _ _ =>
      bk_sum (F := T) w rest right add) nc ny nv)

/-- Sign descent uses just the final successful pass. -/
theorem bsg_negative (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (unit : F e e)
    (nj : ¬ SameRow Q j o) (fade : BOFades Q e o F j) :
    ∃ n, BKDown Q e o F n := by
  obtain ⟨G,path,thin⟩ := fade
  refine bo_last path (fun i H => ¬ SameRow Q i o → BOThin Q e o H →
    ∃ n, BKDown Q e o F n) (fun _ io ni _ => (ni io).elim) ?_ nj thin
  intro _ _ H prev _ _ small
  have src := (bo_layer w data prev).2
  obtain ⟨n,neg⟩ := bk_sign w src (bk_cancel w src (bk_unit w unit prev) small)
  exact ⟨n,bk_earlier w data prev neg⟩

/-- One common positive depth forces a strict reversal for each signed
    multiplier. No success at any intervening depth is required. -/
theorem bsg_later (w : rw_marked Q e o f M D P)
    (left : BOData Q e o R) (right : BOData Q e o U)
    (blank : R e o) (one : U e e) (nj : ¬ SameRow Q j o)
    (lo : BOFades Q e o R j) (hi : BOFades Q e o U j) : BRvCross Q e o R U := by
  intro a ha
  obtain ⟨Y,data,unit,fade,_,totals⟩ := bsg_lower w left right blank one lo hi ha
  obtain ⟨_,n,y,p,hn,nn,_,ny,hp,np,yp⟩ := bsg_negative w data unit nj fade
  obtain ⟨u,nu⟩ := (bo_sum_data w (bo_sum_data w left)).1 n hn nn
  obtain ⟨v,nv⟩ := (bo_sum_data w (bo_sum_data w right)).1 n hn nn
  obtain ⟨b,au,_⟩ := am_total w (am_star_axis w (whole_real w ha)) u
  exact ⟨n,u,v,b,hn,nn,nu,nv,au,p,hp,np,ro_back w (totals n u v y b nu nv ny au) yp⟩

#print axioms bsg_factor
#print axioms bsg_subtract
#print axioms bsg_lower
#print axioms bsg_negative
#print axioms bsg_later
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
