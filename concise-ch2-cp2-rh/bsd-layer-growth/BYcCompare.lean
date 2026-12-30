import BYcPass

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

/-- The two estimates on a single reading imply xy ≤ 2mt².
    The extra unit in the period estimate excludes this. -/
theorem byc_compare (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) (hm : rc_count Q e o m)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (ha : rc_count Q e o a) (hv : rc_count Q e o v)
    (kk : IntrinsicSum Q k k u) (vu : Within Q e o v u)
    (mm : IntrinsicSum Q m m j) (je : IntrinsicSum Q j e q)
    (tt : am_mul Q e o t t d) (qd : am_mul Q e o q d r)
    (xy : am_mul Q e o x y s) (rs : Within Q e o r s)
    (xk : am_mul Q e o x k α) (tm : am_mul Q e o t m β)
    (ba : am_mul Q e o β a γ) (le : Within Q e o α γ)
    (up : ∀ r s, am_mul Q e o y a r → am_mul Q e o t v s → Within Q e o r s) : False := by
  have hβ := count_mul w ht hm tm
  have hd := count_mul w ht ht tt
  have hj := count_add w hm hm mm
  have hq := rc_succ hj je
  obtain ⟨b,hb,jd⟩ := cd_mul w hj hd
  obtain ⟨c,_,bk⟩ := cd_mul w hb hk
  obtain ⟨l,_,sk⟩ := cd_mul w (count_mul w hx hy xy) hk
  obtain ⟨n,_,ya⟩ := cd_mul w hy ha
  obtain ⟨i,_,tv⟩ := cd_mul w ht hv
  obtain ⟨p,_,tu⟩ := cd_mul w ht (count_add w hk hk kk)
  obtain ⟨δ,_,yγ⟩ := cd_mul w hy (count_mul w hβ ha ba)
  obtain ⟨η,_,βi⟩ := cd_mul w hβ (count_mul w ht hv tv)
  obtain ⟨θ,_,mk⟩ := cd_mul w hm hk
  obtain ⟨ι,_,jk⟩ := cd_mul w hj hk
  obtain ⟨μ,_,mu⟩ := cd_mul w hm (count_add w hk hk kk)
  have same := (an_group w).single
    (ad_right w (an_group w) mm mk mk jk) (ag_distrib w kk mk mk mu)
  have dμ := am_move w (bhc_assoc w (aq_comm w jd (cd_axis w hd)) jk bk) am_refl same am_refl
  have βp := aq_quad w tt mu tm tu dμ
  have lc := within_trans w (be_mono w hy le (bhc_assoc w (aq_comm w xy (cd_axis w hy)) xk sk) yγ)
    (within_trans w (be_mono w hβ (up n i ya tv) (packet_commute w ya ba yγ) βi)
      (be_mono w hβ (be_mono w ht vu tv tu) βi βp))
  have sb := be_order w hk nk (count_mul w hx hy xy) hb (aq_comm w sk (cd_axis w hk))
    (aq_comm w bk (cd_axis w hk)) lc
  have qj := be_order w hd (aq_live w tt nt nt) hq hj (aq_comm w qd (cd_axis w hd))
    (aq_comm w jd (cd_axis w hd)) (within_trans w rs sb)
  exact read_no_back w ⟨e,count_one w,am_one_live w,je⟩ qj

#print axioms byc_compare
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
