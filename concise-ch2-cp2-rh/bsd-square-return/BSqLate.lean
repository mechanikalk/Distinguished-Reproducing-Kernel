import BSqCutoff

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

/-- At each proposed common cutoff there are arbitrarily large
    retained primes for which no fixed count passes from then on. -/
theorem bsq_late (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (ij : IntrinsicSum Q i e j)
    (eight : BGbEight Q e m)
    (two : IntrinsicSum Q e e a) (prime : CountPrime Q e o a) :
    ∀ s t, rc_count Q e o s → rc_count Q e o t →
      ∃ p v, CountPrime Q e o p ∧ ¬ CountDvd Q e o p h ∧ Smaller Q e o t p ∧
        rpow_at Q e o p j v ∧ ∀ u, rc_count Q e o u →
          ¬ (∀ n, rc_count Q e o n → Within Q e o s n →
            BSqCheck Q e o m v u n (BODiv Q e o (BFsKeep Q o (fun x => ¬ BFsInside Q e o p x) G))) := by
  intro s t hs ht
  have hi := (bo_layer w (bu_reading w hA hB mask).1 path).1
  have hh := ((bu_mask w hA hB).2 h mask).1
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨c,sc⟩ := plus s e
  obtain ⟨d,cd⟩ := plus c e
  obtain ⟨T',dd⟩ := plus d d
  have hd := rc_succ (rc_succ hs sc) cd
  obtain ⟨z,hz,dt⟩ := cd_mul w hd (count_add w hd hd dd)
  obtain ⟨p,hp,ph,_,zp,tp⟩ := bgb_region w hh nh ht (bce_after w hz) ht
  obtain ⟨b,pb,hb⟩ := bmo_pow w hp.1 hi
  obtain ⟨v,pv,_⟩ := bmo_pow w hp.1 (rc_succ hi ij)
  have small := be_mono w hp.1 (be_pos w hb (bmo_live w hp.2.1 pb))
    (am_one_right w (cd_axis w hp.1)) ((rpow_step w pb ij).mp pv)
  refine ⟨p,v,hp,ph,tp,pv,?_⟩
  intro u hu late
  exact read_no_back w zp (within_trans w small
    (bsq_cutoff w hA hB mask path eight two prime hp ph pv hu hs late c d T' z sc cd dd dt))

#print axioms bsq_late
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
