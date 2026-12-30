import BRcShrink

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

theorem brc_nonunit (w : rw_marked Q e o f M D P)
    (prod : BRcProduct Q e o t j u) (nj : ¬ SameRow Q j o) : ¬ SameRow Q u e := by
  refine (prod (fun i a => rc_count Q e o a ∧ (¬ SameRow Q i o → ¬ SameRow Q a e))
    (fun _ io => ⟨count_one w,fun ni => (ni io).elim⟩) ?_).2 nj
  rintro _ _ a p v ⟨ha,_⟩ _ hp _ pa
  exact ⟨count_mul w hp.1 ha pa,fun _ ve =>
    hp.2.2.1 (factor_one w hp.1 ha (am_move w pa am_refl am_refl ve)).1⟩


/-- A single complementary reading at the current endpoint. -/
def BRcPick (Q : X → X → Prop) (e o A B h i t b k n : X) : Prop :=
  ∃ j u I y, BRcProduct Q e o t j u ∧ ¬ SameRow Q j o ∧ Within Q e o u n ∧
    (BRcWindow Q e o b u n ∨ Within Q e o b j) ∧
    BORepeat Q e o (BFsKeep Q o (fun v => ¬ CountDvd Q e o u v) (BUCoeff Q e o A B h)) i I ∧
    BOTotal Q e o I n y ∧ BEBox Q e o k e n y

/-- The intersection can vary, including its multiplicities. The two
    parts always use the given equation, mask, depth and endpoint. -/
def BRcSome (Q : X → X → Prop) (e o A B h i t : X) : Prop :=
  ∀ k, rc_count Q e o k → ¬ SameRow Q k o → ∀ b, rc_count Q e o b →
    ∃ c, rc_count Q e o c ∧ ∀ n, rc_count Q e o n → ¬ SameRow Q n o →
      Within Q e o c n → BRcPick Q e o A B h i t b k n

/-- The original total at n is bounded by the earlier radius times
    d/(d+1) plus the allowance for the complementary reading at n. -/
theorem brc_change (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hh : rc_count Q e o h)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (ds : IntrinsicSum Q d e s)
    (gap : BRcGap Q e o A B h d s t)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hk : rc_count Q e o k) (hr : rc_count Q e o r) (hb : rc_count Q e o b)
    (sk : am_mul Q e o s k l) (dr : am_mul Q e o d r a) (ae : IntrinsicSum Q a e v)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (earlier : ∀ m z, rc_count Q e o m → Smaller Q e o m n → BRcWindow Q e o b e m →
      BOTotal Q e o G m z → BEBox Q e o k r m z)
    (handle : ∀ j u H z, BRcProduct Q e o t j u →
      (BRcWindow Q e o p u n ∨ Within Q e o p j) →
      BORepeat Q e o (BFsKeep Q o (CountDvd Q e o u) (BUCoeff Q e o A B h)) i H → BOTotal Q e o H n z →
      BRcWindow Q e o b u n ∨ BEBox Q e o l a n z)
    (pick : BRcPick Q e o A B h i t p l n) (orig : BOTotal Q e o G n x) :
    BEBox Q e o l v n x := by
  have data := bu_data w (bu_law w hA hB hh)
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨j,u,I,y,prod,nj,un,late,rest,other,small⟩ := pick
  obtain ⟨_,hu,nu⟩ := brc_data w prod
  obtain ⟨H,z,part,hz,add⟩ := bic_parts w data path hu rest hn nn orig other
  refine be_add w (count_mul w (rc_succ hd ds) hk sk) (count_mul w hd hr dr) (count_one w)
    ?_ small add ae
  refine Or.elim (handle j u H z prod late part hz) ?_ (fun long => long)
  intro window
  obtain ⟨m,hm,mn⟩ := (rc_cases hn).resolve_left nn
  have nm : ¬ SameRow Q m o := fun mo => brc_nonunit w prod nj
    (count_bound_antisymm w
      (within_trans w un ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr
        (am_rev ((rc_add_zero w mo).mp (an_swap w mn)))⟩) (be_pos w hu nu))
  obtain ⟨g,_,um⟩ := cd_mul w hu hm
  obtain ⟨a',ha',na',ma⟩ := cd_drop w hm hu (aq_live w um nu nm)
    (aq_comm w um (cd_axis w hm)) (brc_nonunit w prod nj)
  have ng := bds_harmonic_add w (bo_inside w) (be_pos w ha' na') mn ma
  have old : ∀ i z, rc_count Q e o i → Within Q e o i m → BRcWindow Q e o b e i →
      BOTotal Q e o G i z → BEBox Q e o k r i z := by
    rintro i z hi ⟨f',hf,im⟩ good obs
    obtain ⟨g',fg⟩ := plus f' e
    exact earlier i z hi ⟨g',rc_succ hf fg,roc_live w hf fg,az_rotate w im fg mn⟩ good obs
  exact brc_shrink w hA hB hh hd nd ds gap path hk hr hm sk dr hb old prod nj um
    part hn ng window hz

#print axioms brc_nonunit
#print axioms BRcPick
#print axioms BRcSome
#print axioms brc_change
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
