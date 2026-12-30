import BGbReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- At every power of two the part supported on powers of a retained
    prime contributes just the unit. The full divisor sum is positive,
    so its complement is a count, even on the first pass. -/
theorem bsq_omit (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hp : CountPrime Q e o p) (ph : ¬ CountDvd Q e o p h)
    (two : IntrinsicSum Q e e a) (prime : CountPrime Q e o a)
    (power : rpow_at Q e o a k n) :
    ∀ x, BODiv Q e o (BFsKeep Q o (fun t => ¬ BFsInside Q e o p t) G) n x →
      rc_count Q e o x := by
  obtain ⟨hi,data⟩ := bo_layer w (bu_reading w hA hB mask).1 path
  obtain ⟨_,two',_,div⟩ := ((bu_mask w hA hB).2 h mask).2.1
  have ah := cd_move w div ((an_group w).single two' two) am_refl
  have ap : ¬ CountDvd Q e o a p := fun hit =>
    ph (cd_move w ah (bhc_prime w prime hp hit) am_refl)
  have ok := bfs_inside w hp.1
  have keep := bfs_keep w data ok
  have out := bo_repeat_data w keep
  have inside : BFsInside Q e o p e := by
    rintro q hq ⟨d,hd,qd⟩
    exact (hq.2.2.1 (factor_one w hq.1 hd qd).1).elim
  have unit : BFsKeep Q o (BFsInside Q e o p) G e e :=
    .inl ⟨inside,bk_unit w (bu_start am_refl am_refl) path⟩
  have fixed : ∀ y, BODiv Q e o (BFsKeep Q o (BFsInside Q e o p) G) n y →
      SameRow Q y e := by
    refine rpow_induct power (fun _ d => ∀ y,
      BODiv Q e o (BFsKeep Q o (BFsInside Q e o p) G) d y → SameRow Q y e) ?_ ?_
    · intro _ d _ de y dy
      exact am_rev (out.2.2 e d e y (count_one w) (am_one_live w) (am_rev de)
        (bo_initial w (cd_self w (count_one w)) unit) dy)
    intro _ _ d m prev ih _ ad y my
    have hd := bmo_count w prime.1 prev
    obtain ⟨z,dz⟩ := out.1 d hd (bmo_live w prime.2.1 prev)
    have blank : BFsKeep Q o (BFsInside Q e o p) G m o :=
      .inr ⟨fun hit => ap (hit a prime ⟨d,hd,ad⟩),am_refl⟩
    have zy := (rc_add_zero w am_refl).mp (bv_power w keep prime prev ad dz blank my)
    exact am_trans (am_rev zy) (ih z dz)
  intro x nx
  have hn := bmo_count w prime.1 power
  have nn := bmo_live w prime.2.1 power
  obtain ⟨y,ny⟩ := out.1 n hn nn
  obtain ⟨z,nz⟩ := (bo_repeat_data w data).1 n hn nn
  have yx := bmo_loss_div w keep (bfs_keep w data (bfs_neg ok)) (bfs_add w data ok) ny nx nz
  obtain ⟨j,ij⟩ := (an_group w).reversible.toProbeSum.total i e
  obtain ⟨hz,live⟩ := bpo_positive w hA hB mask two prime (bo_more path ij)
    (roc_live w hi ij) power nz
  obtain ⟨u,hu,ue⟩ := (rc_cases hz).resolve_left live
  have ex := (ag_rows w (fixed y ny) am_refl am_refl).mp yx
  exact count_move w hu ((an_group w).cancel (an_swap w ue) ex am_refl)

#print axioms bsq_omit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
