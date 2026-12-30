import BYsBase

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

/-- Membership in an arm missing r. No infinite choice of extensions
    is needed. Every pair admits the next two extensions. -/
def BYsEven (Q : X → X → Prop) (e o A B : X) (C : X → Prop) (r x : X) : Prop :=
  ∃ H I, BYsPair Q e o A B C r H I ∧ ¬ H r ∧ H x

theorem bys_even (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (closed : BUClosed Q e o A B C) (free : BUFree Q e o A B C r) :
    BYsArm Q e o A B C (BYsEven Q e o A B C r) ∧
    ¬ BYsEven Q e o A B C r r ∧
    ∀ x y z, BYsEven Q e o A B C r x → BYsStep Q e o A B r x y →
      BYsStep Q e o A B r y z → BYsEven Q e o A B C r z := by
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · rintro x ⟨_,_,pair,_,hx⟩
    exact pair.1.1 x hx
  · rintro x y ⟨H,I,pair,nr,hx⟩ xy
    exact ⟨H,I,pair,nr,pair.1.2.1 x y hx xy⟩
  · rintro c x z cc ⟨H,I,pair,nr,hx⟩ line
    exact ⟨H,I,pair,nr,pair.1.2.2 c x z cc hx line⟩
  · rintro ⟨_,_,_,nr,hr⟩
    exact nr hr
  rintro x y z ⟨H,I,pair,nr,hx⟩ xy yz
  obtain ⟨J,first,_,_⟩ := bys_extend w hA hB closed free pair
  obtain ⟨L,second,_,keep⟩ := bys_extend w hA hB closed free first
  have jy := first.2.2.2.2.2.1 x y hx xy
  exact ⟨L,J,second,keep nr,second.2.2.2.2.2.1 y z jy yz⟩

/-- A true tangent gives a strict intermediate span. Its old inputs
    preserve even membership. Each line through t acts by two proper
    steps through r, or preserves the row. -/
theorem bys_drop (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (closed : BUClosed Q e o A B C) (free : BUFree Q e o A B C r)
    (tan : BCuChord Q e o A B r ρ r ρ t u a d)
    (form : BCuQuot Q e o A r r g) (pair : IntrinsicSum Q ρ ρ p)
    (law : am_mul Q e o a p g) :
    BUSpan Q e o A B C r t ∧ ¬ C t ∧ ¬ BUSpan Q e o A B C t r := by
  obtain ⟨start,out,nt,ne⟩ := bys_base w hA hB mask nh closed free tan form pair law
  obtain ⟨arm,miss,twice⟩ := bys_even w hA hB closed free
  have old : ∀ c, C c → BYsEven Q e o A B C r c :=
    fun _ cc => ⟨_,_,start,out,.inl cc⟩
  have ht : BYsEven Q e o A B C r t := ⟨_,_,start,out,.inr (.inl am_refl)⟩
  have line := (bcu_lines w tan).1
  have live : BULive Q e o A B r := ⟨ρ,tan.1⟩
  refine ⟨(bu_span w closed live).2.2 r r t bu_seed bu_seed line,nt,?_⟩
  intro got
  apply miss
  refine bys_action w hA hB arm.1 arm.2.1 old ht ?_ r got
  rintro a x z (ca|ta) hx hit
  · exact arm.2.2 a x z ca hx hit
  have nx := fun (rx : SameRow Q r x) => miss (arm.2.1 x r hx (am_rev rx))
  have tx := byr_move w hit (am_rev ta) am_refl am_refl
  have atR : SameRow Q r z → BYsEven Q e o A B C r z := by
    intro rz
    have edge := byr_swap w (byr_rotate w (byr_swap w tx))
    exact twice x t z hx ⟨byr_move w edge (am_rev rz) am_refl am_refl,fun h => nx h.1⟩
      ⟨byr_move w (byr_rotate w line) am_refl am_refl rz,fun h => ne h.1⟩
  rcases hs_row_cases w r z with rz|nz
  · exact atR rz
  rcases bys_twice w hA hB tan.1 line ne nx tx with xz|rz|⟨y,xy,yz⟩
  · exact arm.2.1 x z hx xz
  · exact atR rz
  exact twice x y z hx ⟨xy,fun h => nx h.1⟩ ⟨yz,fun h => nz h.2⟩

#print axioms BYsEven
#print axioms bys_even
#print axioms bys_drop
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
