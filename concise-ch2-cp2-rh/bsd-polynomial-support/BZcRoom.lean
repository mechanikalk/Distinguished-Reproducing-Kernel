import BZcBand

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

variable {a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ x₂ y₂ z₂ : X}
variable {F₄ G₄ H₄ : X → X → X → X → X → Prop}

variable {F₅ G₅ : X → X → X → X → X → X → Prop}

variable {C' D' t₁ s₁ i₁ j₁ u₁ v₁ : X}
variable {P₄ R₄ S₄ T₄ U₄ V₄ : X → X → X → X → X → Prop}

/-- Leave room for three summands of either sign. -/
def BZcRoom (Q : X → X → Prop) (e o j s u c n x : X) : Prop :=
  ∃ a v, rc_count Q e o a ∧ Box Q e o x a ∧ am_mul Q e o u a v ∧
    BZcSize Q e o j s c n v

theorem bzc_room (w : rw_marked Q e o f M D P)
    (hu : rc_count Q e o u) (uj : rpow_at Q e o u j r)
    (hc : rc_count Q e o c) (rc : am_mul Q e o r c d)
    (hn : rc_count Q e o n) (size : BZcSize Q e o j s c n x) :
    BZcRoom Q e o j s u d n x := by
  obtain ⟨a,b,v,z,ha,box,ab,nv,cv,bz⟩ := size
  obtain ⟨l,hl,ua⟩ := cd_mul w hu ha
  have hr := bmo_count w hu uj
  obtain ⟨y,_,rb⟩ := cd_mul w hr (bmo_count w ha ab)
  obtain ⟨t,_,rz⟩ := cd_mul w hr (count_mul w hc (bmo_count w hn nv) cv)
  exact ⟨a,l,ha,box,ua,l,y,v,t,hl,be_self w hl,(rpow_product w ua uj ab).mpr rb,
    nv,am_compose w rc cv rz,be_mono w hr bz rb rz⟩

theorem bzc_pair (w : rw_marked Q e o f M D P)
    (one : BZcRoom Q e o j s u c n x) (two : BZcRoom Q e o j s u c n y) :
    ∃ a v, rc_count Q e o a ∧ Box Q e o x a ∧ Box Q e o y a ∧ am_mul Q e o u a v ∧
      BZcSize Q e o j s c n v := by
  obtain ⟨a,b,ha,xa,ua,size⟩ := one
  obtain ⟨d,l,hd,yd,ud,other⟩ := two
  rcases bds_bound w (.inl ha) hd with ⟨r,hr,_,dr⟩|ad
  · exact ⟨a,b,ha,xa,be_extent w ⟨r,hr,dr⟩ yd,ua,size⟩
  exact ⟨d,l,hd,be_extent w ad xa,yd,ud,other⟩

/-- All three radii are compared at this same endpoint. -/
theorem bzc_three (w : rw_marked Q e o f M D P)
    (ee : IntrinsicSum Q e e v) (ve : IntrinsicSum Q v e u)
    (one : BZcRoom Q e o j s u c n t) (two : BZcRoom Q e o j s u c n y)
    (three : BZcRoom Q e o j s u c n z)
    (ty : IntrinsicSum Q t y r) (xz : IntrinsicSum Q x z r) :
    BZcSize Q e o j s c n x := by
  obtain ⟨a,b,ha,ta,ya,ua,old⟩ := bzc_pair w one two
  obtain ⟨d,l,hd,ad,zd,ud,g,h,i,q,hg,lg,gh,ni,ci,hq⟩ :=
    bzc_pair w (show BZcRoom Q e o j s u c n a from ⟨a,b,ha,be_self w ha,ua,old⟩) three
  have td := be_extent w (bk_upper w ad) ta
  have yd := be_extent w (bk_upper w ad) ya
  obtain ⟨p,_,vd⟩ := cd_mul w (rc_succ (count_one w) ee) hd
  have dd := ad_right w (an_group w) ee am_one_left am_one_left vd
  have pd := ad_right w (an_group w) ve vd am_one_left ud
  exact ⟨g,h,i,q,hg,be_extent w (bk_upper w lg)
    (bq_box_diff w (be_plus w td yd ty dd) zd xz pd),gh,ni,ci,hq⟩

theorem bzc_move (w : rw_marked Q e o f M D P)
    (out : BOData Q e o G) (agree : BOAgree Q e o F G)
    (band : BZcBand Q e o j s c G) : BZcBand Q e o j s c F := by
  intro n x hn nn read
  obtain ⟨y,obs⟩ := (bo_sum_data w out).1 n hn nn
  obtain ⟨a,b,v,z,ha,box,ab,nv,cv,bz⟩ := band n y hn nn obs
  exact ⟨a,b,v,z,ha,bo_box w (am_rev (bo_forward w out agree read obs)) box,ab,nv,cv,bz⟩

#print axioms BZcRoom
#print axioms bzc_room
#print axioms bzc_pair
#print axioms bzc_three
#print axioms bzc_move
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
