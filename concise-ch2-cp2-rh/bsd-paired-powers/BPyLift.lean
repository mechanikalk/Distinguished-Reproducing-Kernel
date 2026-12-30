import BPyFloor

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

/-- At any two powers two exponents apart the magnitude gains
    a factor of at least the square of the chosen depth bound. -/
theorem bpy_lift (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (blank : BUCoeff Q e o A B h p o) (hr : CountPrime Q e o r) (cut : CountDvd Q e o r h)
    (pp : am_mul Q e o p p d) (rr : am_mul Q e o r r l)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hJ : rc_count Q e o J) (nJ : ¬ SameRow Q J o) (ij : Within Q e o i J)
    (ii : am_mul Q e o J J q)
    (gap : ∃ t, rc_count Q e o t ∧ IntrinsicSum Q q q t ∧ Within Q e o t p)
    (pa : rpow_at Q e o p k a) (da : am_mul Q e o d a c)
    (ax : BSmSize Q e o G a x) (cy : BSmSize Q e o G c y)
    (qx : am_mul Q e o q x v) : Within Q e o v y := by
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  obtain ⟨b,rb,hb⟩ := bmo_pow w hr.1 (rpow_count pa)
  have nb := bmo_live w hr.2.1 rb
  obtain ⟨t,ht,lb⟩ := cd_mul w (count_mul w hr.1 hr.1 rr) hb
  have nt := aq_live w lb (aq_live w rr hr.2.1 hr.2.1) nb
  obtain ⟨z,bz⟩ := data.1 b hb nb
  obtain ⟨s,ts⟩ := data.1 t ht nt
  obtain ⟨hx,x',left,a'⟩ := ax
  obtain ⟨hy,y',right,c'⟩ := cy
  have start := bpy_floor w hA hB mask hp keep blank hr cut pp rr path hJ nJ ij ii gap pa rb left bz
  exact (bpy_turn w hA hB mask hp keep blank hr cut pp rr path hJ nJ ij ii gap
    pa rb da lb left bz right ts start).2.2 x y v ⟨hx,a'⟩ ⟨hy,c'⟩ qx

/-- Iterate the forced gain on the powers of d = p². This estimate
    uses one and the same depth bound for every iteration. -/
theorem bpy_stack (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (blank : BUCoeff Q e o A B h p o) (hr : CountPrime Q e o r) (cut : CountDvd Q e o r h)
    (pp : am_mul Q e o p p d) (rr : am_mul Q e o r r l)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hJ : rc_count Q e o J) (nJ : ¬ SameRow Q J o) (ij : Within Q e o i J)
    (ii : am_mul Q e o J J q)
    (gap : ∃ t, rc_count Q e o t ∧ IntrinsicSum Q q q t ∧ Within Q e o t p)
    (dk : rpow_at Q e o d k a) (qk : rpow_at Q e o q k b)
    (ax : BSmSize Q e o G a x) : Within Q e o b x := by
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have unit := bk_unit w (bu_start am_refl am_refl) path
  have mag := bmag_size_data w data
  have hd := count_mul w hp.1 hp.1 pp
  have nd := aq_live w pp hp.2.1 hp.2.1
  have hq := count_mul w hJ hJ ii
  refine rpow_induct dk (fun k a => ∀ b x, rpow_at Q e o q k b →
    BSmSize Q e o G a x → Within Q e o b x) ?_ ?_ b x qk ax
  · intro k a ko ae b x qk ax
    have be := (rpow_zero_iff w (cd_axis w hq) ko).mp qk
    have ex := mag.2.2 e a e x (count_one w) (am_one_live w) (am_rev ae)
      ⟨count_one w,e,unit,.inl am_refl⟩ ax
    exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_trans be ex)⟩
  intro k j a c prev ih kj da t y qj cy
  obtain ⟨b,qk,_⟩ := bmo_pow w hq (rpow_count prev)
  obtain ⟨x,ax⟩ := mag.1 a (bmo_count w hd prev) (bmo_live w nd prev)
  obtain ⟨v,_,qx⟩ := cd_mul w hq ax.1
  obtain ⟨k',pa⟩ : ∃ j, rpow_at Q e o p j a := by
    refine rpow_induct prev (fun _ m => ∃ j, rpow_at Q e o p j m)
      (fun _ _ _ me => ⟨o,rpow_null (cd_axis w hp.1) am_refl me⟩) ?_
    rintro _ _ m n pm ⟨j,pj⟩ _ dm
    obtain ⟨u,_,pu⟩ := cd_mul w hp.1 (bmo_count w hd pm)
    obtain ⟨v,jv⟩ := (an_group w).reversible.toProbeSum.total j e
    obtain ⟨l,vl⟩ := (an_group w).reversible.toProbeSum.total v e
    exact ⟨l,rpow_succ (rpow_succ pj jv pu) vl (bhc_assoc w pp pu dm)⟩
  exact within_trans w (be_mono w hq (ih b x qk ax) ((rpow_step w qk kj).mp qj) qx)
    (bpy_lift w hA hB mask hp keep blank hr cut pp rr path hJ nJ ij ii gap pa da ax cy qx)

#print axioms bpy_lift
#print axioms bpy_stack
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
