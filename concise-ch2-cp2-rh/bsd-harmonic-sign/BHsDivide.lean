import BHsAverage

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

variable {F₁ X₁ : X}

/-- Remove the auxiliary harmonic clearing before comparing the signed reading. -/
theorem bhs_divide (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (nz : ¬ SameRow Q n o) (nN : Within Q e o n N)
    (full : BIvHarmonic Q e o N l v) (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o)
    (sl : am_mul Q e o s l r) (hF : rc_count Q e o F₁) (hw : Whole Q e o X₁)
    (mean : BOTotal Q e o (BSpSlice Q e o G r) n X₁)
    (vs : am_mul Q e o v s i) (in' : am_mul Q e o i n j)
    (fx : am_mul Q e o F₁ X₁ y)
    (avg : ∀ L H U V k, BIvHarmonic Q e o N L H →
      rpow_at Q e o L e U → rpow_at Q e o H e V → am_mul Q e o U F₁ k →
      ∀ n, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o n N →
        BHsAverage Q e o G k V n) : Box Q e o y j := by
  have hl := full.1
  have nl := full.2.1
  have hv := full.2.2.1
  obtain ⟨k,_,lF⟩ := cd_mul w hl hF
  obtain ⟨Y,ly,_⟩ := am_total w (cd_axis w hl) y
  obtain ⟨B,hB,li⟩ := cd_mul w hl (count_mul w hv hs vs)
  obtain ⟨Z,_,Bn⟩ := cd_mul w hB hn
  have vr := packet_commute w (aq_comm w sl (cd_axis w hl)) vs li
  exact be_drop w hl nl (count_mul w (count_mul w hv hs vs) hn in')
    (whole_mul w (.inl hF) hw fx) ly (bhc_assoc w li in' Bn)
    (avg l v l v k full (rpow_one w (cd_axis w hl)) (rpow_one w (cd_axis w hv)) lF
      n hn nz nN r X₁ B Y Z (count_mul w hs hl sl) (aq_live w sl ns nl)
      mean (am_compose w lF fx ly) vr Bn)

#print axioms bhs_divide
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
