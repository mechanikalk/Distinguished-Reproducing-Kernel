import BXzMask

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

/-- Every positive count supplies both transformed coefficients. -/
theorem bxz_make (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o) (A B : X) :
    ∃ a b c d E J, BXzScale Q e o A B E J r a b c d := by
  obtain ⟨a,ha,rr⟩ := cd_mul w hr hr
  obtain ⟨b,hb,ra⟩ := cd_mul w hr ha
  obtain ⟨c,hc,aa⟩ := cd_mul w ha ha
  obtain ⟨d,hd,bb⟩ := cd_mul w hb hb
  obtain ⟨E,cA,_⟩ := am_total w (cd_axis w hc) A
  obtain ⟨J,dB,_⟩ := am_total w (cd_axis w hd) B
  exact ⟨a,b,c,d,E,J,zr_whole w (.inl hr),nr,rr,ra,aa,bb,cA,dB⟩

/-- All the new omitted primes divide the multiplier, and each
    prime of the multiplier really is omitted. -/
theorem bxz_support (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (ch : BXzScale Q e o A B E J r a b c d) (hr : rc_count Q e o r) :
    Whole Q e o E ∧ Whole Q e o J ∧
    ∃ t s g, am_mul Q e o d d t ∧ am_mul Q e o t t s ∧ am_mul Q e o s h g ∧
      BUMask Q e o E J g ∧ ¬ SameRow Q g o ∧ CountDvd Q e o r g ∧
      ∀ p, CountPrime Q e o p →
        (CountDvd Q e o p g ↔ CountDvd Q e o p r ∨ CountDvd Q e o p h) := by
  have hh := ((bu_mask w hA hB).2 h mask).1
  obtain ⟨_,nr,rr,ra,aa,bb,cA,dB⟩ := id ch
  have ha := count_mul w hr hr rr
  have na := aq_live w rr nr nr
  have hb := count_mul w hr ha ra
  have nb := aq_live w ra nr na
  have hd := count_mul w hb hb bb
  have nd := aq_live w bb nb nb
  obtain ⟨t,ht,dd⟩ := cd_mul w hd hd
  have nt := aq_live w dd nd nd
  obtain ⟨s,hs,tt⟩ := cd_mul w ht ht
  obtain ⟨g,_,sh⟩ := cd_mul w hs hh
  have rb : CountDvd Q e o r b := ⟨a,ha,ra⟩
  have rd : CountDvd Q e o r d := cd_trans w rb ⟨b,hb,bb⟩
  have rt : CountDvd Q e o r t := cd_trans w rd ⟨d,hd,dd⟩
  have rs : CountDvd Q e o r s := cd_trans w rt ⟨t,ht,tt⟩
  have rg : CountDvd Q e o r g := cd_trans w rs ⟨h,hh,sh⟩
  refine ⟨whole_mul w (.inl (count_mul w ha ha aa)) hA cA,whole_mul w (.inl hd) hB dB,
    t,s,g,dd,tt,sh,bxz_mask w ch mask dd tt sh,aq_live w sh (aq_live w tt nt nt) nh,rg,?_⟩
  intro p hp
  constructor
  · intro pg
    rcases count_euclid w hp hs hh sh pg with ps|ph
    · have pt := (bhc_square w hp ht tt).mp ps
      have pd := (bhc_square w hp hd dd).mp pt
      have pb := (bhc_square w hp hb bb).mp pd
      exact .inl ((count_euclid w hp hr ha ra pb).elim (fun pr => pr) (bhc_square w hp hr rr).mp)
    exact .inr ph
  exact fun hit => hit.elim (fun pr => cd_trans w pr rg)
    (fun ph => cd_trans w ph ⟨s,hs,aq_comm w sh (cd_axis w hh)⟩)

#print axioms bxz_make
#print axioms bxz_support
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
