import HBPositive

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {W : X → X → X → (X → X → X → Prop) → Prop}
variable {α : Type} {I : α → Prop} {ι : α}
variable {F : (α → X → Prop) → X → Prop}
variable {A B : X → X → (α → X) → (α → X) → Prop}
variable {J : ((X → X → X) × α × α) → Prop}
variable {H : (((X → X → X) × α × α) → X → Prop) → X → Prop}
variable {N : (X × (((X → X → X) × α × α) → X)) × (X × (((X → X → X) × α × α) → X))}
variable {Φ Ρ : ((X → X → X) × α × α) → X}
variable {C : X → X → X → X → X → X → X → X → X → X → Prop}
variable {U V Y Z : (X × (((X → X → X) × α × α) → X)) × (X × (((X → X → X) × α × α) → X))}
variable {a₁ b₁ a₂ b₂ : X}
variable {D₀ E₀ : X → X → Prop}
variable {S : X → Prop} {G : (X → X → Prop) → X → Prop}

variable {T₁ T₂ T₃ : X → X → X → Prop}
variable {J₀ : X → X → Prop}

/-- Keep the original graph while passing from a prime-power site to its
    measured table. -/
theorem hb_view (site : HASite Q e o K L i p a u h r D₀) :
    ∃ T₁, HBView Q e o h r T₁ := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,twin,ev,part,wn,_⟩ := site
  exact ⟨_,_,_,_,_,_,_,_,_,twin.1,twin.2.2.2.1,ev,part,wn,rfl⟩

/-- The count test is independent of the observer calculation. -/
theorem hb_ratio (w : rw_marked Q e o f M D P)
    (aa : IntrinsicSum Q a a l) (lr : am_mul Q e o l r e)
    (bb : IntrinsicSum Q b b n) (ns : am_mul Q e o n s e)
    (rk : Aligned Q e k) :
    am_mul Q e o k r s ↔ am_mul Q e o k b a := by
  have nr : ¬ SameRow Q r o := fun zero => am_one_live w ((am_zero w lr).mpr (.inr zero))
  have nn : ¬ SameRow Q n o := fun zero => am_one_live w ((am_zero w ns).mpr (.inl zero))
  obtain ⟨j,kn,_⟩ := am_total w rk n
  have nk := aq_comm w kn (ad_axis w ns)
  constructor
  · intro kr
    obtain ⟨y,kb,_⟩ := am_total w rk b
    have jl := ho_cancel w nr (am_compose w nk kr ns) lr
    exact am_move w kb am_refl am_refl (ri_half_unique w (ag_distrib w bb kb kb kn) aa jl)
  intro kb
  obtain ⟨u,kr,_⟩ := am_total w rk r
  obtain ⟨_,nu,_⟩ := am_total w (ad_axis w ns) u
  have jl := (an_group w).single (ag_distrib w bb kb kb kn) aa
  have ne := am_congr w (am_compose w nk kr nu) lr jl am_refl
  exact am_move w kr am_refl am_refl
    ((am_cancel w nn nu ns).mpr ne)

theorem hb_count (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i)
    (left : HASite Q e o K L i p a u h r D₀) (right : HASite Q e o K L i q b v h s E₀)
    (one : HBView Q e o h r T₁) (two : HBView Q e o h s T₂)
    (rc : Aligned Q e c) :
    HBFit Q e T₁ T₂ (am_mul Q e o c) ↔ ∃ k, NormAt Q e o c k ∧ am_mul Q e o k b a := by
  obtain ⟨_,_,aa,lr⟩ := ha_weight w k' l' hi left
  obtain ⟨_,_,bb,ns⟩ := ha_weight w k' l' hi right
  have rk : ∀ k, NormAt Q e o c k → Aligned Q e k := by
    rintro _ ⟨_,cd,cc⟩
    exact am_closed w cc (am_star_axis w (am_star_rev w cd))
  refine (hb_exact w one two rc).trans ⟨?_,?_⟩
  · rintro ⟨k,mag,kr⟩
    exact ⟨k,mag,(hb_ratio w aa lr bb ns (rk k mag)).mp kr⟩
  rintro ⟨k,mag,kb⟩
  exact ⟨k,mag,(hb_ratio w aa lr bb ns (rk k mag)).mpr kb⟩

/-- An isometric forward trial fixes the reverse multiplier by the
    old two-observer comparison alone. Its phase need not be positive. -/
theorem hb_reverse (w : rw_marked Q e o f M D P)
    (left : HASite Q e o K L i p a u h r D₀) (right : HASite Q e o K L i q b v h s E₀)
    (one : HBView Q e o h r T₁) (two : HBView Q e o h s T₂)
    (fit : HBFit Q e T₁ T₂ (am_mul Q e o c))
    (cr : am_mul Q e o c r x) (ds : am_mul Q e o d s y) :
    HACommon Q e o D₀ E₀ x y ↔ am_mul Q e o c d e := by
  have rc := ad_axis w cr
  obtain ⟨_,⟨j,cj,cc⟩,kr⟩ := (hb_exact w one two rc).mp fit
  have rr := ro_self w (hb_positive w one).1
  have ps := hb_positive w two
  obtain ⟨z,jr,_⟩ := am_total w (am_star_axis w (am_star_rev w cj)) r
  obtain ⟨_,cz,_⟩ := am_total w rc z
  have cs := am_move w cz am_refl am_refl (am_rev (am_assoc w cc jr kr cz))
  have nc : ¬ SameRow Q c o := fun co => ps.2 ((am_zero w cs).mpr (.inl co))
  have ry := am_closed w ds (am_star_axis w (ro_self w ps.1))
  obtain ⟨_,_,yt,ty,_⟩ := am_star_total w ry
  have xz := ac_star_product w cj rr cr jr
  have swap : HACommon Q e o D₀ E₀ x y ↔ SameRow Q z y := by
    refine (ha_reverse w left right yt (am_star_axis w xz)).trans ⟨?_,?_⟩
    · exact fun tx => am_star_congr w xz ty (am_rev tx)
    exact fun zy => am_star_congr w yt (am_star_rev w xz) (am_rev zy)
  refine swap.trans ⟨?_,?_⟩
  · intro zy
    obtain ⟨_,cd,_⟩ := am_total w rc d
    have eq := ho_cancel w ps.2 (am_compose w cd ds
      (am_move w cs am_refl zy am_refl)) am_one_left
    exact am_move w cd am_refl am_refl eq
  intro cd
  obtain ⟨_,cy,_⟩ := am_total w rc y
  exact (am_cancel w nc cs cy).mpr (am_assoc w cd ds am_one_left cy)

#print axioms hb_view
#print axioms hb_ratio
#print axioms hb_count
#print axioms hb_reverse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
