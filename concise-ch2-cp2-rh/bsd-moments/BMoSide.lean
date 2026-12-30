import BMoFar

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

/-- On one fixed side, the positive part of the total eventually
    satisfies y^K ≤ c i^(2K-1). The other side is unrestricted. -/
def BMoSide (Q : X → X → Prop) (e o : X) (F : X → X → Prop) : Prop :=
  ∃ a c d L K B, (SameRow Q a e ∨ IntrinsicSum Q a e o) ∧ rc_count Q e o c ∧
    rc_count Q e o d ∧ rc_count Q e o L ∧ IntrinsicSum Q L e K ∧ IntrinsicSum Q L K B ∧
    ∀ i u x p z, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o d i →
      BOTotal Q e o F i u → am_mul Q e o a u x → rpow_at Q e o i B p →
      am_mul Q e o c p z → BMoCap Q e o K x z

/-- Magnifying all readings by m magnifies the cap by m^K. -/
theorem bmo_side (w : rw_marked Q e o f M D P)
    (side : BMoSide Q e o F) (hm : rc_count Q e o m) :
    ∃ k c d L K B, (SameRow Q k m ∨ IntrinsicSum Q k m o) ∧ Whole Q e o k ∧
      rc_count Q e o c ∧ rc_count Q e o d ∧ rc_count Q e o L ∧
      IntrinsicSum Q L e K ∧ IntrinsicSum Q L K B ∧
      ∀ i u x p z, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o d i →
        BOTotal Q e o F i u → am_mul Q e o k u x → rpow_at Q e o i B p →
        am_mul Q e o c p z → BMoCap Q e o K x z := by
  obtain ⟨a,h,d,L,K,B,sign,hh,hd,hl,lk,sum,bound⟩ := side
  have ha : Whole Q e o a := by
    rcases sign with ae|neg
    · exact .inl (count_move w (count_one w) (am_rev ae))
    exact .inr ⟨e,count_one w,an_swap w neg⟩
  obtain ⟨k,ma,_⟩ := am_total w (cd_axis w hm) a
  have km : SameRow Q k m ∨ IntrinsicSum Q k m o := by
    rcases sign with ae|neg
    · exact .inl (am_congr w ma (am_one_right w (cd_axis w hm)) am_refl ae)
    exact .inr (ag_distrib w neg ma (am_one_right w (cd_axis w hm)) (am_zero_right w (cd_axis w hm)))
  obtain ⟨g,mg,hg⟩ := bmo_pow w hm (rc_succ hl lk)
  obtain ⟨c,hc,gh⟩ := cd_mul w hg hh
  refine ⟨k,c,d,L,K,B,km,whole_mul w (.inl hm) ha ma,hc,hd,hl,lk,sum,?_⟩
  intro i u x p z hi ni di read ku ip cp
  obtain ⟨j,au,_⟩ := am_total w (am_star_axis w (whole_real w ha)) u
  obtain ⟨v,_,hp⟩ := cd_mul w hh (bmo_count w hi ip)
  obtain ⟨y,t,hy,jy,yt,tv⟩ := bound i u j p v hi ni di read au ip hp
  obtain ⟨r,hr,my⟩ := cd_mul w hm hy
  obtain ⟨s,_,gt⟩ := cd_mul w hg (bmo_count w hy yt)
  exact ⟨r,s,hr,be_mono w hm jy (bhc_assoc w ma au ku) my,
    (rpow_product w my mg yt).mpr gt,be_mono w hg tv gt (bhc_assoc w gh hp cp)⟩

#print axioms BMoSide
#print axioms bmo_side
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
