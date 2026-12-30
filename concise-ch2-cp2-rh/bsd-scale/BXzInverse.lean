import BXzBase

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

/-- Reverse the same coordinate change, including both coefficients. -/
theorem bxz_inverse (w : rw_marked Q e o f M D P)
    (ch : BXzScale Q e o A B E J r a b c d) :
    ∃ s l m n p, BXzScale Q e o E J A B s l m n p ∧
      (∀ x u, am_mul Q e o a x u ↔ am_mul Q e o l u x) ∧
      (∀ y v, am_mul Q e o b y v ↔ am_mul Q e o m v y) := by
  obtain ⟨hr,nr,rr,ra,aa,bb,cA,dB⟩ := ch
  obtain ⟨s,axis,ns,_,rs,sr,_⟩ := am_inverse w (zr_axis w hr) nr
  have hs := bp_div w hr (zr_whole w (.inl (count_one w))) nr rs
  obtain ⟨l,ss,_⟩ := am_total w axis s
  obtain ⟨m,sl,_⟩ := am_total w axis l
  obtain ⟨n,ll,_⟩ := am_total w (am_closed w ss axis) l
  obtain ⟨p,mm,_⟩ := am_total w (am_closed w sl (am_closed w ss axis)) m
  have la := aq_quad w sr sr ss rr am_one_left
  have al := aq_quad w rs rs rr ss am_one_left
  have mb := aq_quad w sr la sl ra am_one_left
  have bm := aq_quad w rs al ra sl am_one_left
  have nc := aq_quad w la la ll aa am_one_left
  have pd := aq_quad w mb mb mm bb am_one_left
  exact ⟨s,l,m,n,p,⟨hs,ns,ss,sl,ll,mm,bhc_assoc w nc cA am_one_left,
    bhc_assoc w pd dB am_one_left⟩,
    fun _ _ => ⟨fun ax => bhc_assoc w la ax am_one_left,fun lu => bhc_assoc w al lu am_one_left⟩,
    fun _ _ => ⟨fun by' => bhc_assoc w mb by' am_one_left,fun mv => bhc_assoc w bm mv am_one_left⟩⟩

theorem bxz_point (w : rw_marked Q e o f M D P)
    (ch : BXzScale Q e o A B E J r a b c d)
    (hx : am_mul Q e o a x u) (hy : am_mul Q e o b y v)
    (pt : BUPoint Q e o A B x y) : BUPoint Q e o E J u v := by
  obtain ⟨hr,_,rr,ra,_,_,_,dB⟩ := id ch
  have ha := zr_mul w hr hr rr
  exact ⟨zr_mul w ha pt.1 hx,zr_mul w (zr_mul w hr ha ra) pt.2.1 hy,
    bxz_error w ch hx hy (am_zero_right w (ad_axis w dB)) pt.2.2⟩

theorem bxz_live (w : rw_marked Q e o f M D P)
    (ch : BXzScale Q e o A B E J r a b c d)
    (hx : am_mul Q e o a x u) : BULive Q e o A B x ↔ BULive Q e o E J u := by
  constructor
  · rintro ⟨y,pt⟩
    obtain ⟨v,hy,_⟩ := am_total w (ad_axis w ch.2.2.2.2.2.1) y
    exact ⟨v,bxz_point w ch hx hy pt⟩
  rintro ⟨v,pt⟩
  obtain ⟨s,l,m,n,p,inv,xx,_⟩ := bxz_inverse w ch
  obtain ⟨y,vy,_⟩ := am_total w (ad_axis w inv.2.2.2.2.2.1) v
  exact ⟨y,bxz_point w inv ((xx x u).mp hx) vy pt⟩

#print axioms bxz_inverse
#print axioms bxz_point
#print axioms bxz_live
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
