import BIcReturn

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

/-- At a fresh prime the same column recurrence holds on the multiples of u.
    Off those multiples all three readings vanish together. -/
theorem bjt_column (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hh : rc_count Q e o h)
    (hu : rc_count Q e o u) (hp : CountPrime Q e o p)
    (fresh : ¬ CountDvd Q e o p u) (keep : ¬ CountDvd Q e o p h)
    (pa : BUCoeff Q e o A B h p a) (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (pn : am_mul Q e o p n m)
    (rx : BFsKeep Q o (CountDvd Q e o u) (BUCoeff Q e o A B h) n x)
    (sy : BKStride Q e o (BFsKeep Q o (CountDvd Q e o u) (BUCoeff Q e o A B h)) p n y)
    (mz : BFsKeep Q o (CountDvd Q e o u) (BUCoeff Q e o A B h) m z) :
    ∃ b c, am_mul Q e o a x b ∧ am_mul Q e o p y c ∧ IntrinsicSum Q z c b := by
  have stable := bic_stable w hu hp fresh
  have next := stable n m hn nn pn
  have prev (d : X) (hd : rc_count Q e o d) (pd : am_mul Q e o p d n) :
      CountDvd Q e o u d ↔ CountDvd Q e o u n :=
    stable d n hd (fun dz => nn ((am_zero w pd).mpr (.inr dz))) pd
  rcases rx with ⟨un,fx⟩|⟨miss,xo⟩
  · have fz := (mz.resolve_right (fun no => no.1 (next.mp un))).2
    have stride : BKStride Q e o (BUCoeff Q e o A B h) p n y := by
      rcases sy with ⟨d,hd,pd,ky⟩|blank
      · exact .inl ⟨d,hd,pd,(ky.resolve_right (fun no => no.1 ((prev d hd pd).mpr un))).2⟩
      exact .inr blank
    obtain ⟨c,b,py,ax,eq⟩ := be_column_multiple w (bu_law w hA hB hh) hp keep pa hn pn fz fx stride
    exact ⟨b,c,ax,py,eq⟩
  have zo := (mz.resolve_left (fun hit => miss (next.mpr hit.1))).2
  have yo : SameRow Q y o := by
    rcases sy with ⟨d,hd,pd,ky⟩|blank
    · exact (ky.resolve_left (fun hit => miss ((prev d hd pd).mp hit.1))).2
    exact blank.2
  have ra := bx_box_axis w (be_column_box w hA hB hh hp keep pa)
  exact ⟨o,o,am_move w (am_zero_right w ra) am_refl (am_rev xo) am_refl,
    am_move w (am_zero_right w (cd_axis w hp.1)) am_refl (am_rev yo) am_refl,
    (rc_add_zero w am_refl).mpr zo⟩

#print axioms bjt_column
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
