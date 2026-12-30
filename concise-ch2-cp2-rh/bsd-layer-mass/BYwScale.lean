import BYwJoin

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

/-- The scale t is any positive multiplier. A source m uses only
    positions through (mt)². The product of the clearing and the
    constant from the one retained prime is fixed in c. -/
def BYwScale (Q : X → X → Prop) (e o : X) (G : X → X → Prop) (q c m a : X) : Prop :=
  ∀ t b n z, rc_count Q e o t → ¬ SameRow Q t o →
    am_mul Q e o m t b → am_mul Q e o b b n → am_mul Q e o a b z →
    BYwGain Q e o G q c m n z

theorem byw_root_order (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b)
    (aa : am_mul Q e o a a x) (bb : am_mul Q e o b b y)
    (xy : Within Q e o x y) : Within Q e o a b := by
  obtain ⟨p,two⟩ := (an_group w).reversible.toProbeSum.total e e
  exact bmo_order w ha hb (count_one w) two
    (rpow_succ (rpow_one w (cd_axis w ha)) two aa)
    (rpow_succ (rpow_one w (cd_axis w hb)) two bb) xy

theorem byw_start (w : rw_marked Q e o f M D P)
    (hl : rc_count Q e o l) (hL : rc_count Q e o E)
    (lL : am_mul Q e o l E c)
    (base : ∀ n, rc_count Q e o n → ¬ SameRow Q n o → BYqMass Q e o G q l e n)
    (me : SameRow Q m e) (ha : rc_count Q e o a) (ae : Within Q e o a E) :
    BYwScale Q e o G q c m a := by
  intro t b n z ht nt mt bb ab
  have bt := am_congr w mt am_one_left me am_refl
  have hb := count_move w ht (am_rev bt)
  have nb : ¬ SameRow Q b o := fun bo => nt (am_trans (am_rev bt) bo)
  obtain ⟨H,v,k,s,part,scan,vv,lk,ns⟩ :=
    base n (count_mul w hb hb bb) (aq_live w bb nb nb)
  have hv := byq_count w part scan
  obtain ⟨u,hu,lv⟩ := cd_mul w hl hv
  obtain ⟨g,_,ll⟩ := cd_mul w hl hl
  obtain ⟨y,_,uu⟩ := cd_mul w hu hu
  have sy := be_mono w (count_mul w hv hv vv) (count_square_bound w hl ll)
    (aq_comm w lk (cd_axis w (count_mul w hv hv vv)))
    (aq_comm w (aq_quad w lv lv ll vv uu) (cd_axis w (count_mul w hv hv vv)))
  have bu := byw_root_order w hb hu bb uu (within_trans w ns sy)
  obtain ⟨d,_,cv⟩ := cd_mul w (count_mul w hl hL lL) hv
  refine ⟨H,v,d,⟨part.1,?_⟩,scan,cv,bmo_mul w ha hu ae bu ab
    (bhc_assoc w (aq_comm w lL (cd_axis w hL)) lv cv)⟩
  intro i x hi ni ix
  rcases part.2 i x hi ni ix with xo|⟨im,size⟩
  · exact .inl xo
  refine .inr ⟨?_,size⟩
  intro j r hj jj
  exact Iff.trans (show CountDvd Q e o m j ↔ CountDvd Q e o e j from
    ⟨fun div => cd_move w div me am_refl,fun div => cd_move w div (am_rev me) am_refl⟩)
    (im j r hj jj)

#print axioms BYwScale
#print axioms byw_root_order
#print axioms byw_start
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
