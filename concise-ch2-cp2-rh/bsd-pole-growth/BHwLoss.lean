import BHwMax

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

/-- Count exactly the marked hits in the largest eligible box for this
    prime. With no eligible box or on any other index the count is zero. -/
def BHwLoss (Q : X → X → Prop) (e o A B h d p l : X) : Prop :=
  (BPgPrime Q e o h p ∧ ∃ r, BHwMax Q e o A B p r ∧ BCeTotal Q e o A B h d r l) ∨
  (¬ (BPgPrime Q e o h p ∧ ∃ r, rc_count Q e o r ∧ BHwFits Q e o A B p r) ∧
    SameRow Q l o)

theorem bhw_count (loss : BHwLoss Q e o A B h d p l) : rc_count Q e o l := by
  rcases loss with ⟨_,_,_,common⟩|⟨_,lo⟩
  · exact common.1
  exact rc_null lo

theorem bhw_data (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (prime : CountPrime Q e o d) :
    BOData Q e o (BHwLoss Q e o A B h d) := by
  have hh := ((bu_mask w hA hB).2 h mask).1
  have test := bpg_test w hh
  refine ⟨?_,fun _ _ _ _ loss => .inl (bhw_count loss),?_⟩
  · intro p hp np
    rcases test.1 p hp np with keep|skip
    · rcases bhw_max w hA hB hp with ⟨r,top⟩|no
      · obtain ⟨l,common⟩ := bce_common w top.1 top.2.1.1 top.2.1.2.1 mask nh prime
        exact ⟨l,.inl ⟨keep,r,top,common⟩⟩
      exact ⟨o,.inr ⟨fun ⟨_,r,hr,ok⟩ => no r hr ok,am_refl⟩⟩
    exact ⟨o,.inr ⟨fun hit => skip hit.1,am_refl⟩⟩
  rintro p q x y hp np pq (⟨keep,r,top,left⟩|⟨no,xo⟩)
    (⟨other,s,second,right⟩|⟨miss,yo⟩)
  · have rs := second.2.2 r top.1 (bhw_move w pq top.2.1)
    have sr := top.2.2 s second.1 (bhw_move w (am_rev pq) second.2.1)
    exact count_bound_antisymm w
      (bce_mono w top.1 top.2.1.1 top.2.1.2.1 mask nh second.1 rs left right)
      (bce_mono w second.1 second.2.1.1 second.2.1.2.1 mask nh top.1 sr right left)
  · exact (miss ⟨(test.2 p q hp np pq).mp keep,r,top.1,bhw_move w pq top.2.1⟩).elim
  · exact (no ⟨(test.2 p q hp np pq).mpr other,s,second.1,bhw_move w (am_rev pq) second.2.1⟩).elim
  exact am_trans xo (am_rev yo)

/-- A nonzero entry forces an actual first direction. -/
theorem bhw_first (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (two : IntrinsicSum Q e e d) (prime : CountPrime Q e o d)
    (loss : BHwLoss Q e o A B h d p l) (nl : ¬ SameRow Q l o) :
    BUIndependent Q e o A B e := by
  obtain ⟨⟨hp,ph⟩,r,top,common⟩ := loss.resolve_right (fun miss => nl miss.2)
  obtain ⟨hr,⟨ar,br,wide⟩,_⟩ := top
  obtain ⟨x,y,gate,pt⟩ := (bce_live w hr ar br hp wide (common.2 p hp ph wide).1).mp nl
  exact bpo_one w two prime hA hB ⟨x,⟨y,pt⟩,gate.2⟩

/-- For every requested number, all but finitely many primes make
    at least that many contributions. The original mask divides t. -/
theorem bhw_many (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (two : IntrinsicSum Q e e d) (prime : CountPrime Q e o d)
    (ind : BUIndependent Q e o A B e) (hk : rc_count Q e o k) :
    ∃ t, rc_count Q e o t ∧ ¬ SameRow Q t o ∧ CountDvd Q e o h t ∧
      ∀ p l, BPgPrime Q e o t p → BHwLoss Q e o A B h d p l → Within Q e o k l := by
  obtain ⟨r,hr,ar,br,all⟩ := bce_many w hA hB mask nh two prime ind hk
  obtain ⟨g,hg,ng,wide⟩ := bce_wide w hr
  have hh := ((bu_mask w hA hB).2 h mask).1
  obtain ⟨t,ht,gt⟩ := cd_mul w hh hg
  have div : CountDvd Q e o h t := ⟨g,hg,gt⟩
  have right : CountDvd Q e o g t := ⟨h,hh,aq_comm w gt (cd_axis w hg)⟩
  refine ⟨t,ht,aq_live w gt nh ng,div,?_⟩
  rintro p l ⟨hp,pt⟩ loss
  have keep : BPgPrime Q e o h p := ⟨hp,fun ph => pt (cd_trans w ph div)⟩
  have ok : BHwFits Q e o A B p r :=
    ⟨ar,br,wide p hp (fun pg => pt (cd_trans w pg right))⟩
  obtain ⟨_,s,top,common⟩ := loss.resolve_right (fun no => no.1 ⟨keep,r,hr,ok⟩)
  exact all s l top.1 (top.2.2 r hr ok) common

#print axioms BHwLoss
#print axioms bhw_count
#print axioms bhw_data
#print axioms bhw_first
#print axioms bhw_many
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
