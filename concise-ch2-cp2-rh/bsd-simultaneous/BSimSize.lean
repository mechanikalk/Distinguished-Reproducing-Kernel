import BSimRange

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

/-- A nonempty range contains an actual prime strictly above t.
    Thus the upper bound s can serve as the next lower threshold. -/
theorem bsim_rise (w : rw_marked Q e o f M D P)
    (range : BSimRange Q e o A B h F G b l t s x y z)
    (hb : rc_count Q e o b) (nb : ¬ SameRow Q b o)
    (ht : rc_count Q e o t) (bl : Within Q e o b l) :
    Within Q e o t s := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,all⟩ := range
  obtain ⟨_,_,_,_,⟨p,hp,pm⟩,cols⟩ := all b hb nb (bo_inside w) bl
  obtain ⟨pt,ps,_⟩ := (cols p hp).2 pm
  apply within_trans w _ ps
  exact (bds_bound w (.inl ht) hp.1).resolve_left (by
    rintro ⟨v,hv,_,pv⟩
    exact pt ⟨v,hv,pv⟩)

/-- Uniformly in the interval, all its observed primes admit every
    multiplier g with g l ≤ t. The cutoff on b is independent of
    the point, both endpoints above it, the threshold and g. -/
theorem bsim_size (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o) :
    ∃ a, rc_count Q e o a ∧ ∀ b l t s x y z, Within Q e o a b →
      BSimRange Q e o A B h F G b l t s x y z →
      ∀ c p a n v, rc_count Q e o c → ¬ SameRow Q c o →
        Within Q e o b c → Within Q e o c l →
        CountPrime Q e o p → BVAt Q e o p z c →
        BOrLoss Q e o A B h F G c p a n → BKAt Q e o (BODiv Q e o G) n p v →
        ∀ g d₁ v₁ v₂ n₁, rc_count Q e o g → am_mul Q e o g l d₁ → Within Q e o d₁ t →
          am_mul Q e o k v v₁ → am_mul Q e o g v₁ v₂ → am_mul Q e o n n n₁ → Box Q e o v₂ n₁ := by
  obtain ⟨j,ij⟩ := (an_group w).reversible.toProbeSum.total i e
  have next := bo_more path ij
  have data := (bo_layer w (bu_reading w hA hB mask).1 next).2
  obtain ⟨a,ha,gain⟩ := bam_gain w data (bcv_first w hA hB mask nh next) k hk nk
  refine ⟨a,ha,?_⟩
  intro b l t s x y z ab range c p r n v hc nc bc cl hp zc loss obs g d₁ v₁ v₂ n₁ hg gl dt kv gv nn
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,all⟩ := range
  obtain ⟨_,_,_,_,_,cols⟩ := all c hc nc bc cl
  obtain ⟨pt,_⟩ := (cols p hp).2 ((cols p hp).1.mpr zc)
  obtain ⟨d,hd,gc⟩ := cd_mul w hg hc
  have dl := be_mono w hg cl gc gl
  have dp := (bds_bound w (.inl hd) hp.1).resolve_left (by
    rintro ⟨a,ha,_,pa⟩
    exact pt (within_trans w (within_trans w ⟨a,ha,pa⟩ dl) dt))
  exact gain p n c r v g d v₁ v₂ n₁ hp.1 hp.2.1 (within_trans w ab bc)
    loss.2.2.1 loss.2.2.2.1 obs hg gc dp kv gv nn

#print axioms bsim_rise
#print axioms bsim_size
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
