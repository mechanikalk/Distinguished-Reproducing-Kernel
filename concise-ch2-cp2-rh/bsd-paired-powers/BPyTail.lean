import BPyDense
import BPyProduct
import BPyPositive
import BPyLarge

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

/-- Except at finitely many primes, a nonnegative column is positive.
    Keep the layer fixed. The split on 2J times the original prime
    entry is exhaustive and is internal to the proof. -/
theorem bpy_tail (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
    BVOutside Q e o (fun p =>
      (∀ k a x, rpow_at Q e o p k a → G a x → rc_count Q e o x) →
      ∀ k a x, rpow_at Q e o p k a → G a x → rc_count Q e o x ∧ ¬ SameRow Q x o) := by
  have src := (bu_reading w hA hB mask).1
  have hi := (bo_layer w src path).1
  obtain ⟨hh,⟨r,two,hr,cut⟩,_⟩ := (bu_mask w hA hB).2 h mask
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨J,ij⟩ := plus i e
  have hJ := rc_succ hi ij
  have nJ := roc_live w hi ij
  obtain ⟨l,jj⟩ := plus J J
  obtain ⟨t,ll⟩ := plus l l
  have hl := count_add w hJ hJ jj
  have ht := count_add w hl hl ll
  have nt := aq_live w ((ri_double w two).mpr ll) hr.2.1
    (aq_live w ((ri_double w two).mpr jj) hr.2.1 nJ)
  obtain ⟨d,hd,tt⟩ := cd_mul w ht ht
  obtain ⟨q,hq,ii⟩ := cd_mul w hJ hJ
  obtain ⟨s,qq⟩ := plus q q
  have hs := count_add w hq hq qq
  obtain ⟨b,ds⟩ := plus d s
  have hb := count_add w hd hs ds
  obtain ⟨c,hc,nc,cover⟩ := count_common_multiple w hb
  refine bv_map (bv_join w (bv_keep hh nh) (bv_keep hc nc)) ?_
  rintro p hp ⟨keep,miss⟩ pos
  obtain ⟨D,hD,_,bd⟩ := (bds_bound w (.inl hp.1) hb).resolve_right
    (fun small => miss (cover p hp.1 hp.2.1 small))
  have bp : Within Q e o b p := ⟨D,hD,bd⟩
  obtain ⟨v,fp⟩ := src.1 p hp.1 hp.2.1
  obtain ⟨u,lv,_⟩ := am_total w (cd_axis w hl) v
  have hu := whole_mul w (.inl hl) (src.2.1 p v hp.1 hp.2.1 fp) lv
  rcases bds_bound w hu hp.1 with ⟨a,ha,_,pa⟩|up
  · obtain ⟨z,tv,_⟩ := am_total w (cd_axis w ht) v
    obtain ⟨m,pp⟩ := plus p p
    have pu : Within Q e o p u := ⟨a,ha,pa⟩
    have gap := bds_harmonic_add w pu pu pp (ad_right w (an_group w) ll lv lv tv)
    exact bpy_large w hA hB mask hp keep fp hr cut path ht nt tt
      (within_trans w ⟨s,hs,ds⟩ bp) tv ⟨m,pp,gap⟩ pos
  exact bpy_positive w hA hB mask hp keep fp hr cut path hJ nJ ⟨e,count_one w,ij⟩ jj lv up ii
    ⟨s,hs,qq,within_trans w ⟨d,hd,an_swap w ds⟩ bp⟩ pos

/-- Fading at this very depth rules out eventual nonnegativity on
    whole prime-power columns at the same depth. -/
theorem bpy_active (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (thin : BOThin Q e o G) :
    ¬ BVOutside Q e o (fun p => ∀ k a x, rpow_at Q e o p k a → G a x → rc_count Q e o x) := by
  intro eventual
  obtain ⟨t,ht,nt,columns⟩ := bv_join w (bpy_tail w hA hB mask nh path) eventual
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have unit := bk_unit w (bu_start am_refl am_refl) path
  have fac := bsp_factor w hA hB ((bu_mask w hA hB).2 h mask).1 path
  have positive := bpy_product w (t := t) data unit fac
    (fun p hp miss => (columns p hp miss).1 (columns p hp miss).2)
  have out := bsp_rough_data w data ht nt
  have same : BOAgree Q e o (BSpRough Q e o t G) (BSpRough Q e o t G) :=
    fun n _ _ hn nn => out.2.2 n n _ _ hn nn am_refl
  have fades := (bsl_layer w hA hB mask path ht nt (j := o)).mpr ⟨G,bo_begin am_refl,thin⟩
  exact bpy_dense w data ht nt positive
    ((bo_replace w out out same (bo_begin (n := o) am_refl) am_refl).mp fades)

#print axioms bpy_tail
#print axioms bpy_active
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
