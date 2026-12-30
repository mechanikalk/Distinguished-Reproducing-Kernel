import BZbBand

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

theorem bzb_move (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (out : BOData Q e o G)
    (agree : BOAgree Q e o F G) (band : BZbBand Q e o k r d b G) :
    BZbBand Q e o k r d b F := by
  intro n x hn nn read
  obtain ⟨y,obs⟩ := (bo_sum_data w (bo_sum_data w out)).1 n hn nn
  have xy := (bo_total_iff w data out).mpr agree n x y hn nn read obs
  have move : ∀ v, BEBox Q e o k v n y → BEBox Q e o k v n x := by
    rintro v ⟨a,l,z,ky,sq,vl,box⟩
    exact ⟨a,l,z,am_move w ky am_refl (am_rev xy) am_refl,sq,vl,box⟩
  obtain ⟨early,late⟩ := band n y hn nn obs
  exact ⟨move r early,fun bn => move d (late bn)⟩

/-- One larger count can serve both as a global radius and as the threshold. -/
theorem bzb_relax (w : rw_marked Q e o f M D P)
    (rs : Within Q e o r s) (bt : Within Q e o b t)
    (band : BZbBand Q e o k r d b F) : BZbBand Q e o k s d t F := by
  intro n x hn nn read
  obtain ⟨early,late⟩ := band n x hn nn read
  exact ⟨be_more w hn rs early, fun tn => late (within_trans w bt tn)⟩

theorem bzb_scale (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hl : rc_count Q e o l) (nl : ¬ SameRow Q l o) (hm : rc_count Q e o m)
    (hr : rc_count Q e o r) (lm : am_mul Q e o l m k)
    (band : BZbBand Q e o k r l b F) : BZbBand Q e o m r e b F := by
  intro n x hn nn read
  obtain ⟨early,late⟩ := band n x hn nn read
  have hx := bo_signed w (bo_sum_data w data) read
  obtain ⟨s,_,lr⟩ := cd_mul w hl hr
  have rs := be_mono w hr (be_pos w hl nl) (am_one_right w (cd_axis w hr))
    (aq_comm w lr (cd_axis w hr))
  exact ⟨be_reduce w hl nl hm hr hn hx lm lr (be_more w hn rs early),
    fun bn => be_reduce w hl nl hm (count_one w) hn hx lm
      (am_one_right w (cd_axis w hl)) (late bn)⟩

#print axioms bzb_move
#print axioms bzb_relax
#print axioms bzb_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
