import BWsHit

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

/-- Remove all primes through the chosen lower endpoint before
    finding a half unit. Transfer the charge to the original cut.
    Neither the depth nor its signed row changes. -/
theorem bws_tail (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (thin : BOThin Q e o G) (two : IntrinsicSum Q e e p)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) :
    (∀ b, rc_count Q e o b → ¬ SameRow Q b o →
      ∃ n, BAInterval Q e o (BNpOnly Q e o (BSpRough Q e o t G)) p b n) ∧
    BAUnbounded Q e o (BNpOnly Q e o (BSpRough Q e o t G)) := by
  obtain ⟨hi,data⟩ := bo_layer w (bu_reading w hA hB mask).1 path
  have unit := bk_unit w (bu_start am_refl am_refl) path
  have fac := bsp_factor w hA hB ((bu_mask w hA hB).2 h mask).1 path
  have ha := rc_succ (count_one w) two
  have src := bnp_only w (bsp_rough_data w data ht nt)
  suffices blocks : ∀ b, rc_count Q e o b → ¬ SameRow Q b o →
      ∃ n, BAInterval Q e o (BNpOnly Q e o (BSpRough Q e o t G)) p b n from
    ⟨blocks,bsp_tail_unbounded w src ha (ri_two_live w two) blocks⟩
  intro b hb nb
  obtain ⟨d,hd,nd,early⟩ := count_common_multiple w hb
  obtain ⟨u,hu,td⟩ := cd_mul w ht hd
  have nu := aq_live w td nt nd
  have raw := bsp_rough_data w data hu nu
  have out := bnp_only w raw
  have same : BOAgree Q e o (BSpRough Q e o u G) (BSpRough Q e o u G) :=
    fun n _ _ hn nn => raw.2.2 n n _ _ hn nn am_refl
  have fades := (bsl_layer w hA hB mask path hu nu (j := o)).mpr ⟨G,bo_begin am_refl,thin⟩
  have keep := (bo_replace w raw raw same (bo_begin (n := o) am_refl) am_refl).mp fades
  obtain ⟨s,hs,ns,all⟩ := bmd_family w hA hB mask nh hu nu hi
  obtain ⟨n,l,v,y,hn,hl,nl,cover,charge,av,ly⟩ := bws_hit w data unit fac hu nu hs ns
    (all i G path (bo_inside w)).2 two keep
  refine ⟨n,bnp_interval w src out ?_ ?_ hb nb hn hl nl cover charge ha av ly⟩
  · rintro m x y hm nm orig (⟨power,⟨_,yo⟩|⟨avoid,my⟩⟩|⟨_,yo⟩)
    · exact .inl yo
    · have keep : BSpAvoid Q e o t m :=
        fun p hp pm pt => avoid p hp pm (cd_trans w pt ⟨d,hd,td⟩)
      exact .inr (src.2.2 m m y x hm nm am_refl (.inl ⟨power,.inr ⟨keep,my⟩⟩) orig)
    exact .inl yo
  rintro m y hm nm mb (⟨⟨p,k,hp,pow,nk⟩,⟨_,yo⟩|⟨avoid,_⟩⟩|⟨_,yo⟩)
  · exact yo
  · have pm := (multiplicity_support w hp ((multiplicity_power w hp pow p).1 am_refl)).mpr nk
    have pd := cd_trans w pm (early m hm nm mb)
    exact (avoid p hp pm (cd_trans w pd ⟨t,ht,aq_comm w td (cd_axis w hd)⟩)).elim
  exact yo

#print axioms bws_tail
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
