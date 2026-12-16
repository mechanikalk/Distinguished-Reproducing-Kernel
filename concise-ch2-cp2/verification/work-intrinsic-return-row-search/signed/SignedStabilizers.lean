import SignedQuarter

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {R S T : X → X → Prop}

/-- The zero row is the fixed set of the common square. -/
theorem hs_group_zero (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (x : X) :
    hs_half K x x ↔ SameRow Q x o := by
  refine (hs_group_opposite w first second x x).trans ⟨fun h => (an_fixed w h).mp am_refl,?_⟩
  intro xo
  exact (ag_rows w xo xo am_refl).mpr ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1

/-- Orthogonality is recognizable by the same group, even when a
    point is zero. One symmetry must perform both tasks. -/
theorem hs_group_perp (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (x y : X) :
    (∃ T v, TableAction K T ∧ T x x ∧ T y v ∧ hs_half K y v) ↔ ap_value Q e o x y o := by
  constructor
  · rintro ⟨T,v,h,xx,yv,half⟩
    have neg := (hs_group_opposite w first second y v).mp half
    obtain ⟨a,yx,_⟩ := ap_total w y x
    have vx := (hs_action_linear w first second h).1 yv xx yx
    obtain ⟨b,ab,_⟩ := (an_group w).inverse a
    have ba := ap_unique w (hs_negate_pair w neg ab yx) vx
    have ao := (an_fixed w ab).mp (am_rev ba)
    exact ap_swap w (ap_compat w yx am_refl am_refl ao) am_star_zero
  intro xy
  obtain ⟨T,h,xx,_,rev⟩ := hs_group_reflection w first second x
  obtain ⟨v,yv,_⟩ := (an_group w).inverse y
  exact ⟨T,v,h,xx,rev y v (ap_swap w xy am_star_zero) yv,
    (hs_group_opposite w first second y v).mpr yv⟩

/-- In the incidence definition the zero row is aligned with every
    point. In the stabilizer definition its fixed set contains only
    the zero row. The explicit zero alternative reconciles the two. -/
theorem hs_group_aligned (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (x y : X) :
    (hs_half K x x ∨ ∀ T, TableAction K T → T x x → T y y) ↔ Aligned Q x y := by
  have zero := hs_group_zero w first second x
  have line := hs_group_line w first second x y
  have atzero (yo : SameRow Q y o) : Aligned Q x y := by
    have z := (am_is_zero w).mpr yo
    exact rw_align (.inr (fun ⟨k,_,yk⟩ => z k yk))
  constructor
  · rintro (h|h)
    · have z := (am_is_zero w).mpr (zero.mp h)
      exact rw_align (.inr (fun ⟨k,xk,_⟩ => z k xk))
    obtain ⟨a,⟨_,yo⟩|⟨H,J,p,_,xy⟩⟩ := line.mp h
    · exact atzero yo
    exact (p.1.2.2 xy x).mp am_unit
  intro h
  rcases ro_cases w x with xo|nx
  · exact .inl (zero.mpr xo)
  right
  apply line.mpr
  rcases ro_cases w y with yo|ny
  · exact ⟨o,am_move w am_zero_left am_refl am_refl (am_rev yo)⟩
  obtain ⟨H,J,p,xy⟩ := rsl_orbit w (fun z => nx ((am_is_zero w).mp z))
    (fun z => ny ((am_is_zero w).mp z)) h
  obtain ⟨a,ea⟩ := p.1.1 e
  exact ⟨a,am_of p ea xy⟩

/-- Paired changes of scale reconstructed from point symmetries and
    the zero outputs. Each change preserves the lines individually.
    The two changes together must carry contacts forward. -/
def hs_guided (K : X → X → X → Prop) (H J : X → X → Prop) :=
  let along (i x : X) := hs_half K i i ∨ ∀ T, TableAction K T → T i i → T x x
  let motion (A : X → X → Prop) :=
    (∀ x, ∃ y, A x y) ∧ (∀ y, ∃ x, A x y) ∧
    ∀ {x y}, A x y → ∀ i, along i x ↔ along i y
  let hit (x y : X) := ∃ z, hs_half K z z ∧ K x y z
  motion H ∧ motion J ∧ ∀ {x y u v}, H x u → J y v → hit x y → hit u v

theorem hs_guided_contact (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (x y : X) :
    ((∃ z, hs_half K z z ∧ K x y z) ↔ Links K x y) ∧
    ((∃ z, hs_half L z z ∧ L x y z) ↔ Links L x y) := by
  have sol : rax_solution Q e K L := rax_solution_iff.mpr
    (au_criterion.mpr ⟨o,f,M,D,P,w,first,second⟩)
  obtain ⟨p,q⟩ := hs_links_cells w first second
  have zero := hs_group_zero w first second
  have other (z) := (hs_half_both sol z z).symm.trans (zero z)
  refine ⟨⟨?_,fun h => ⟨o,(zero o).mpr am_refl,(p x y).mp h⟩⟩,
    ⟨?_,fun h => ⟨o,(other o).mpr am_refl,(q x y).mp h⟩⟩⟩
  · rintro ⟨z,zz,xy⟩
    exact (p x y).mpr ((first _ _ _).mpr
      ((ac_move w am_refl am_refl ((zero z).mp zz)).1 ((first _ _ _).mp xy)))
  rintro ⟨z,zz,xy⟩
  exact (q x y).mpr ((second _ _ _).mpr
    ((ac_move w am_refl am_refl ((other z).mp zz)).2 ((second _ _ _).mp xy)))

theorem hs_guided_iff (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (H J : X → X → Prop) :
    (hs_guided K H J ↔ pmv_pair Q H J) ∧ (hs_guided L H J ↔ pmv_pair Q H J) := by
  have sol : rax_solution Q e K L := rax_solution_iff.mpr
    (au_criterion.mpr ⟨o,f,M,D,P,w,first,second⟩)
  have transport (A : X → X → X → Prop)
      (same : ∀ R, TableAction K R ↔ TableAction A R)
      (half : ∀ x, hs_half K x x ↔ hs_half A x x)
      (hit : ∀ x y, (∃ z, hs_half A z z ∧ A x y z) ↔ Links A x y)
      (side : Equivalent Q (Links A) ∨ Equivalent (po_flip Q o) (Links A)) :
      hs_guided A H J ↔ pmv_pair Q H J := by
    have ray (i x) :
        (hs_half A i i ∨ ∀ T, TableAction A T → T i i → T x x) ↔ Aligned Q i x :=
      Iff.trans ⟨fun h => h.imp (half i).mpr (fun t T g => t T ((same T).mp g)),
        fun h => h.imp (half i).mp (fun t T g => t T ((same T).mpr g))⟩
        (hs_group_aligned w first second i x)
    have transfer : pmv_pair (Links A) H J ↔ pmv_pair Q H J := by
      rcases side with d|d
      · exact ⟨au_motion d.reverse,au_motion d⟩
      exact ⟨fun p => au_motion (an_flip w).2.1 (hs_flip_motion (hs_flip_marked w)
        (au_motion d.reverse p)),fun p => au_motion d (hs_flip_motion w p)⟩
    have axes (i x) : Aligned Q i x ↔ Aligned (Links A) i x := by
      rcases side with d|d
      · exact aligned_change d i x
      exact (mi_align w.1 (an_map w).1).symm.trans (aligned_change d i x)
    have line (i x) := (ray i x).trans (axes i x)
    refine Iff.trans ?_ transfer
    constructor
    · rintro ⟨⟨a,b,c⟩,⟨d,e',f'⟩,g⟩
      exact ⟨⟨a,b,fun t i => (line i _).symm.trans ((c t i).trans (line i _))⟩,
        ⟨d,e',fun t i => (line i _).symm.trans ((f' t i).trans (line i _))⟩,
        fun t u z => (hit _ _).mp (g t u ((hit _ _).mpr z))⟩
    rintro ⟨⟨a,b,c⟩,⟨d,e',f'⟩,g⟩
    exact ⟨⟨a,b,fun t i => (line i _).trans ((c t i).trans (line i _).symm)⟩,
      ⟨d,e',fun t i => (line i _).trans ((f' t i).trans (line i _).symm)⟩,
      fun t u z => (hit _ _).mpr (g t u ((hit _ _).mp z))⟩
  have sides := au_pair w first second
  exact ⟨transport K (fun _ => Iff.rfl) (fun _ => Iff.rfl)
      (fun _ _ => (hs_guided_contact w first second _ _).1)
      (sides.elim (fun t => .inl t.1) (fun t => .inr t.2)),
    transport L (fun R => (hs_same_group sol R).2) (fun x => hs_half_both sol x x)
      (fun _ _ => (hs_guided_contact w first second _ _).2)
      (sides.elim (fun t => .inr t.2) (fun t => .inl t.1))⟩

#print axioms hs_group_zero
#print axioms hs_group_perp
#print axioms hs_group_aligned
#print axioms hs_guided
#print axioms hs_guided_contact
#print axioms hs_guided_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
