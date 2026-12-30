import BRcGain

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
variable {E₀ : X → Prop}

/-- A single cutoff works even when all occurrences use just
    one prime or when the support varies at every endpoint. -/
theorem brc_band (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (ds : IntrinsicSum Q d e s)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (gap : BRcGap Q e o A B h d s t)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o) :
    ∃ b, rc_count Q e o b ∧ ∀ m, rc_count Q e o m → ¬ SameRow Q m o → Within Q e o b m →
      (∃ j u x y v, BRcProduct Q e o t j u ∧ rpow_at Q e o d j x ∧ rpow_at Q e o s j y ∧
        am_mul Q e o x m v ∧ Within Q e o v y) ∧
      ∀ j u x y v c H n z, BRcProduct Q e o t j u →
        rpow_at Q e o d j x → rpow_at Q e o s j y → am_mul Q e o x m v → Within Q e o v y →
        am_mul Q e o u m c →
        BORepeat Q e o (BFsKeep Q o (CountDvd Q e o u) (BUCoeff Q e o A B h)) i H →
        rc_count Q e o n → Within Q e o n c → BOTotal Q e o H n z → BEBox Q e o k e n z := by
  have data := (bu_reading w hA hB mask).1
  have hh := ((bu_mask w hA hB).2 h mask).1
  obtain ⟨b,hb,early⟩ := bic_start w (bo_layer w data path).2 (bcv_first w hA hB mask nh path) k hk nk
  refine ⟨b,hb,?_⟩
  intro m hm nm bm
  obtain ⟨j,x,y,v,hj,dx,sy,xm,le⟩ := bic_power w hd nd ds hm
  obtain ⟨u,prod⟩ := bic_supply w ht nt hj
  refine ⟨⟨j,u,x,y,v,brc_distinct prod,dx,sy,xm,le⟩,?_⟩
  intro l a x y v c H n z pr dx' sy' xm' vy am more hn nc read
  obtain ⟨g,_,mk⟩ := cd_mul w hm hk
  have out := (bo_layer w (bfs_keep w data (bic_test w (brc_data w pr).2.1)) more).2
  exact be_reduce w hm nm hk (count_one w) hn (bo_signed w (bo_sum_data w out) read)
    mk (am_one_right w (cd_axis w hm))
    (brc_gain w hA hB hh hd nd ds gap path hk hm hm (fun i z hi => early m i z hm bm hi)
      pr hm mk dx' sy' (aq_comm w xm' (cd_axis w hm)) vy am more hn nc read)

/-- A single prime supplies arbitrarily long products. The threshold
    works for every eligible prime and for all larger exponents. -/
theorem brc_single (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (ds : IntrinsicSum Q d e s)
    (gap : BRcGap Q e o A B h d s t)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o) :
    ∃ b, rc_count Q e o b ∧ ∀ m, rc_count Q e o m → ¬ SameRow Q m o → Within Q e o b m →
      ∀ p j u v c H n z, CountPrime Q e o p → ¬ CountDvd Q e o p t →
        rpow_at Q e o p j u → am_mul Q e o d m v → Within Q e o v j → am_mul Q e o u m c →
        BORepeat Q e o (BFsKeep Q o (CountDvd Q e o u) (BUCoeff Q e o A B h)) i H →
        rc_count Q e o n → Within Q e o n c → BOTotal Q e o H n z → BEBox Q e o k e n z := by
  have data := (bu_reading w hA hB mask).1
  have hh := ((bu_mask w hA hB).2 h mask).1
  obtain ⟨b,hb,early⟩ := bic_start w (bo_layer w data path).2 (bcv_first w hA hB mask nh path) k hk nk
  refine ⟨b,hb,?_⟩
  intro m hm nm bm p j u v c H n z hp pt pow dm vj um more hn nc read
  have nj : ¬ SameRow Q j o := by
    intro jo
    obtain ⟨g,hg,vg⟩ := vj
    exact aq_live w dm nd nm (ro_proper w (roc_nonnegative w (count_mul w hd hm dm))
      (roc_nonnegative w hg) ((ag_rows w am_refl am_refl jo).mp vg)).1
  have prod := (brc_power w hp pt pow).2 nj
  obtain ⟨g,_,mk⟩ := cd_mul w hm hk
  have out := (bo_layer w (bfs_keep w data (bic_test w (brc_data w prod).2.1)) more).2
  exact be_reduce w hm nm hk (count_one w) hn (bo_signed w (bo_sum_data w out) read)
    mk (am_one_right w (cd_axis w hm))
    (brc_length w hA hB hh hd nd ds gap path hk hm hm (fun i z hi => early m i z hm bm hi)
      prod hm mk dm vj um more hn nc read)

#print axioms brc_band
#print axioms brc_single
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
