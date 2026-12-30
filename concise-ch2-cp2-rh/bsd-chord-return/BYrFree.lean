import BYrSide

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
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- The two possible returns at r each close the old family together
    with r and its chords to that family. Every new member of this
    closure can recover r. -/
theorem byr_stop (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (closed : BUClosed Q e o A B C) (pt : BUPoint Q e o A B r ρ)
    (free : BUFree Q e o A B C r) : ¬ BYrBack Q e o A B C r := by
  intro back
  let H := fun x => C x ∨ SameRow Q r x ∨ BYrSide Q e o A B C r x
  have rule : BUClosed Q e o A B H := by
    refine ⟨?_,?_,?_⟩
    · rintro x (cx|rx|⟨_,_,_,hit⟩)
      · exact closed.1 x cx
      · exact bu_live_move w ⟨ρ,pt⟩ rx
      obtain ⟨_,v,_,_,_,chord⟩ := byr_chord w hit
      exact ⟨v,chord.2.1⟩
    · rintro x y (cx|rx|side) xy
      · exact .inl (closed.2.1 x y cx xy)
      · exact .inr (.inl (am_trans rx xy))
      exact .inr (.inr (byr_side_at w side xy))
    intro x y z hx hy line
    rcases hs_row_cases w r z with rz|nz
    · exact .inr (.inl rz)
    have step := fun {u v} (hu : H u) (sv : BYrSide Q e o A B C r v)
        (test : BULine Q e o A B u v z) =>
      byr_side_step w hA hB closed free.1 pt back hu sv test nz
    rcases hx with cx|rx|sx
    · rcases hy with cy|ry|sy
      · exact .inl (closed.2.2 x y z cx cy line)
      · exact .inr (.inr ⟨nz,x,cx,byr_rotate w
          (byr_move w (byr_swap w line) (am_rev ry) am_refl am_refl)⟩)
      exact step (.inl cx) sy line
    · rcases hy with cy|ry|sy
      · exact .inr (.inr ⟨nz,y,cy,byr_rotate w
          (byr_move w line (am_rev rx) am_refl am_refl)⟩)
      · have ret := byr_move w line (am_rev rx) (am_rev ry) am_refl
        rcases back with root|⟨i,ci,prior⟩
        · exact (nz (am_rev (broot_line w hA hB mask nh root am_refl am_refl ret))).elim
        have ni := fun ri => free.1 (closed.2.1 i r ci (am_rev ri))
        exact .inl (closed.2.1 i z ci (byr_unique w hA hB mask nh pt prior ret ni nz))
      exact step (.inr (.inl rx)) sy line
    exact step hy sx (byr_swap w line)
  obtain ⟨x,rx,cx,lost⟩ := free.2 r bu_seed free.1
  have hx := rx H rule (fun _ hit => .inl hit) (.inr (.inl am_refl))
  apply lost
  intro J family incl seed
  rcases hx with old|same|⟨_,y,cy,hit⟩
  · exact (cx old).elim
  · exact family.2.1 x r seed (am_rev same)
  exact family.2.2 x y r seed (incl y cy) (byr_rotate w (byr_swap w hit))

theorem byr_live (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (closed : BUClosed Q e o A B C) (free : BUFree Q e o A B C r)
    (pt : BUPoint Q e o A B r ρ) : ¬ SameRow Q ρ o :=
  fun eq => byr_stop w hA hB mask nh closed pt free (.inl (bcu_move w pt am_refl eq))

theorem byr_miss (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (closed : BUClosed Q e o A B C) (free : BUFree Q e o A B C r)
    (cy : C y) (left : BCuChord Q e o A B r ρ y v i j a c) : ¬ SameRow Q r i :=
  fun ri => byr_stop w hA hB mask nh closed left.1 free (.inr ⟨y,cy,
    byr_move w (bcu_lines w (byr_turn w left)).1 am_refl (am_rev ri) am_refl⟩)

#print axioms byr_stop
#print axioms byr_live
#print axioms byr_miss
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
