import BHwReturn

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

/-- A stride by p carries the old support u to p*u. At the next
    occurrence all three terms have the same support p*(p*u), even
    when p already divides u. The original omitted column is zero there. -/
theorem brc_column (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hh : rc_count Q e o h)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (pa : BUCoeff Q e o A B h p a) (hu : rc_count Q e o u)
    (pu : am_mul Q e o p u v) (pv : am_mul Q e o p v r) :
    ∀ n x y z, rc_count Q e o n → ¬ SameRow Q n o →
      BFsKeep Q o (CountDvd Q e o r) (BUCoeff Q e o A B h) n x →
      BKStride Q e o (BFsKeep Q o (CountDvd Q e o v) (BUCoeff Q e o A B h)) p n y →
      BKStride Q e o (BKStride Q e o (BFsKeep Q o (CountDvd Q e o u)
        (BUCoeff Q e o A B h)) p) p n z → BEEq Q e o p a x y z o := by
  have stride : ∀ (b c : X) (G H : X → X → Prop), rc_count Q e o b → am_mul Q e o p b c →
      (∀ d t, H d t → BFsKeep Q o (CountDvd Q e o b) G d t) →
      ∀ m t, BKStride Q e o H p m t →
        BFsKeep Q o (CountDvd Q e o c) (BKStride Q e o G p) m t := by
    rintro b c G H hb pb sub m t (⟨d,hd,pd,dt⟩|⟨miss,to'⟩)
    · have test : CountDvd Q e o b d ↔ CountDvd Q e o c m := by
        constructor
        · rintro ⟨k,hk,bk⟩
          obtain ⟨l,_,ck⟩ := cd_mul w (count_mul w hp.1 hb pb) hk
          exact ⟨k,hk,am_move w ck am_refl am_refl (am_assoc w pb bk ck pd)⟩
        rintro ⟨k,hk,ck⟩
        obtain ⟨l,hl,bk⟩ := cd_mul w hb hk
        obtain ⟨s,_,pl⟩ := cd_mul w hp.1 hl
        have dl := (am_cancel w hp.2.1 pd pl).mpr (am_assoc w pb bk ck pl)
        exact ⟨k,hk,am_move w bk am_refl am_refl (am_rev dl)⟩
      rcases sub d t dt with ⟨yes,val⟩|⟨no,to'⟩
      · exact .inl ⟨test.mp yes,.inl ⟨d,hd,pd,val⟩⟩
      exact .inr ⟨fun hit => no (test.mpr hit),to'⟩
    exact .inr ⟨fun hit => miss (cd_trans w ⟨b,hb,pb⟩ hit),to'⟩
  obtain ⟨box,rel⟩ := bfs_column w hA hB hh hp keep pa
  have hv := count_mul w hp.1 hu pu
  intro n x y z hn nn left first second
  have mid := stride v r (BUCoeff Q e o A B h) _ hv pv (fun _ _ read => read) n y first
  have last := stride v r (BKStride Q e o (BUCoeff Q e o A B h) p) _ hv pv
    (stride u v (BUCoeff Q e o A B h) _ hu pu (fun _ _ read => read)) n z second
  rcases left with ⟨rn,nx⟩|⟨no,xo⟩
  · exact rel n x y z o hn nn nx (mid.resolve_right (fun miss => miss.1 rn)).2
      (last.resolve_right (fun miss => miss.1 rn)).2 (.inl ⟨cd_trans w ⟨v,hv,pv⟩ rn,am_refl⟩)
  have yo := (mid.resolve_left (fun hit => no hit.1)).2
  have zo := (last.resolve_left (fun hit => no hit.1)).2
  exact ⟨o,o,o,am_move w (am_zero_right w (cd_axis w hp.1)) am_refl (am_rev zo) am_refl,
    am_move w (am_zero_right w (bx_box_axis w box)) am_refl (am_rev yo) am_refl,
    (rc_add_zero w am_refl).mpr xo,(rc_add_zero w am_refl).mpr am_refl⟩

#print axioms brc_column
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
