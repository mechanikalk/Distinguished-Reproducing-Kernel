import OPLockLineLast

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

/-- A single coefficient works for every shift of the same
    scan, including every representative of its final index. -/
theorem op_lock_line_scan (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hp : rc_count Q e o p) (np : ¬ SameRow Q p o)
    (pp : am_mul Q e o p p a) (hz : rc_count Q e o z) (pz : CountDvd Q e o p z)
    (base : OPBatch Q e o d o k u) :
    ∃ c, rc_count Q e o c ∧ CountDvd Q e o p c ∧
      ∀ t s g l v, rc_count Q e o t → am_mul Q e o z t s → IntrinsicSum Q s d g →
        SameRow Q l k → OPBatch Q e o g o l v →
        ∃ r b, am_mul Q e o t c r ∧ IntrinsicSum Q u r b ∧ CongruentCount Q e o a v b := by
  have hd := rc_succ (count_one w) two
  refine op_batch_induct base (fun k u =>
    ∃ c, rc_count Q e o c ∧ CountDvd Q e o p c ∧
      ∀ t s g l v, rc_count Q e o t → am_mul Q e o z t s → IntrinsicSum Q s d g →
        SameRow Q l k → OPBatch Q e o g o l v →
        ∃ r b, am_mul Q e o t c r ∧ IntrinsicSum Q u r b ∧ CongruentCount Q e o a v b) ?_ ?_
  · intro k u ko ue
    refine ⟨o,rc_null am_refl,cd_zero w hp am_refl,?_⟩
    intro t s g l v ht zt sd lk batch
    have hg := count_add w (count_mul w hz ht zt) hd sd
    have ve := op_lock_line_zero w hg batch (am_trans lk ko)
    exact ⟨o,e,am_zero_right w (cd_axis w ht),(rc_add_zero w am_refl).mpr ue,
      residue_of_row w (count_mul w hp hp pp) (aq_live w pp np np)
        (count_move w (count_one w) (am_rev ve)) ve⟩
  rintro i j r x b n v y old ⟨c,hc,pc,prior⟩ ij dj or' xx be nv
  obtain ⟨hi,hv,_⟩ := op_batch_live w hd (rc_null am_refl) old
  have hj := rc_succ hi ij
  have dx := am_move w dj am_refl am_refl ((rc_add_zero w am_refl).mp (an_swap w or'))
  have hx := count_mul w hd hj dx
  have hb := count_mul w hx hx xx
  have hn := rc_succ hb be
  obtain ⟨l,hl,zb⟩ := cd_mul w hz hb
  have pl := cd_trans w pz ⟨b,hb,zb⟩
  obtain ⟨f',hf,cn⟩ := cd_mul w hc hn
  obtain ⟨g',hg,lv⟩ := cd_mul w hl hv
  obtain ⟨m,fg⟩ := (an_group w).reversible.toProbeSum.total f' g'
  refine ⟨m,count_add w hf hg fg,cd_add w (cd_trans w pc ⟨n,hn,cn⟩)
    (cd_trans w pl ⟨v,hv,lv⟩) fg,?_⟩
  intro t s g k u ht zt sd kj batch
  obtain ⟨i',v',x',b',n',ii',prev,gx,sq,step,last⟩ := op_lock_line_last w hi ij batch kj
  obtain ⟨C,A,tl,nC,left⟩ := op_lock_line_norm w two hp np pp hz pz hj dx xx be zb ht zt sd gx sq step
  obtain ⟨E,B,tc,vE,right⟩ := prior t s g i' v' ht zt sd ii' prev
  exact op_lock_line_product w hp np pp ht hn hv hl hc pl pc nv cn lv fg tl nC left tc vE right last

#print axioms op_lock_line_scan
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
