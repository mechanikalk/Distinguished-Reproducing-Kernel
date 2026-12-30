import BFrPrime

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
variable {E₀ : X → Prop}

/-- An omitted position is blank. On the other positions the
    very same magnitude contributes to both scans. -/
theorem bfr_small (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (small : BCrSmall Q e o (BSmSize Q e o G)) :
    BCrSmall Q e o (BSmSize Q e o (BSpRough Q e o d G)) := by
  have src := bmag_size_data w (bsp_rough_data w data hd nd)
  have dst := bmag_size_data w data
  have le : ∀ i x y, rc_count Q e o i → ¬ SameRow Q i o →
      BSmSize Q e o (BSpRough Q e o d G) i x → BSmSize Q e o G i y → Within Q e o x y := by
    rintro i x y hi ni ⟨hx,u,(⟨_,uo⟩|⟨_,iu⟩),sgn⟩ iy
    · have xo : SameRow Q x o := by
        rcases sgn with ux|xu
        · exact am_trans (am_rev ux) uo
        exact (rc_add_zero w uo).mp xu
      exact ⟨y,iy.1,an_swap w ((rc_add_zero w xo).mpr am_refl)⟩
    exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr
      (dst.2.2 i i x y hi ni am_refl ⟨hx,u,iu,sgn⟩ iy)⟩
  intro k hk nk
  obtain ⟨b,hb,all⟩ := small k hk nk
  refine ⟨b,hb,?_⟩
  intro n x u z hn nn bn first kx sq
  obtain ⟨y,last⟩ := bo_exists w dst (rc_null am_refl) hn
  obtain ⟨v,ky,_⟩ := am_total w (cd_axis w hk) y
  have hx := (biv_seen w first (fun _ _ _ _ _ hit => hit.1)).1
  exact ⟨u,count_mul w hk hx kx,within_trans w (be_mono w hk
    (bsz_scan_le w src dst le first last) kx ky)
      (bk_upper w (all n y v z hn nn bn last ky sq)),.inl am_refl⟩

#print axioms bfr_small
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
