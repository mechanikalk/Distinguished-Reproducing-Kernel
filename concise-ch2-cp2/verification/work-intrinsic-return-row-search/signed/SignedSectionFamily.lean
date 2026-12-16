import SignedSections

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
variable {K L U V : X → X → X → Prop} {R S T : X → X → Prop}
variable {sign : Bool} {a' b' c' d' i' j' k' l' u' v' x' y' z' : X}

/-- Represent the alternating functional of a fixed point by a contact
    direction. The direction is the conjugate of the second coordinate
    along e minus the conjugate of the first along f. -/
theorem hs_section_direction (w : rw_marked Q e o f M D P) (y : X) :
    ∃ j, ∀ {x z}, wa Q e f o x y z → ap_value Q e o x j z := by
  have g := an_group w
  obtain ⟨c,yc,_⟩ := ap_total w y e
  obtain ⟨d,yd,_⟩ := ap_total w y f
  obtain ⟨i,ri,_,ic,_⟩ := am_star_total w yc.1
  obtain ⟨l,rl,_,ld,_⟩ := am_star_total w yd.1
  obtain ⟨u,if',_⟩ := am_total w ri f
  obtain ⟨j,uj⟩ := g.reversible.onto u l
  refine ⟨j,?_⟩
  rintro x z ⟨a,b,c',d',p,q,xe,xf,ye,yf,ad,bc,zq⟩
  have xk := ah_right w xe (am_star_move w ld am_refl (ap_unique w yd yf))
    (am_one_right w rl) ad
  have xu := ah_right w xf (am_star_move w ic am_refl (ap_unique w yc ye)) if' bc
  obtain ⟨r,xj,_⟩ := ap_total w x j
  obtain ⟨m,qr⟩ := g.reversible.toProbeSum.total q r
  have mp := ap_unique w (ah_add_right w xu xj uj qr) xk
  exact ap_compat w xj am_refl am_refl (g.cancel qr (an_swap w zq) mp)

theorem hs_section_reverse (w : rw_marked Q e o f M D P) (x : X) :
    ∃ i, ∀ {y a}, wa Q e f o x y a → ap_value Q e o y i a := by
  have g := an_group w
  obtain ⟨j,h⟩ := hs_section_direction w x
  obtain ⟨i,ji,_⟩ := g.inverse j
  refine ⟨i,?_⟩
  intro y a area
  obtain ⟨b,ab,_⟩ := g.inverse a
  have yj := h (wa_flip w area ab)
  obtain ⟨c,yi,_⟩ := ap_total w y i
  obtain ⟨m,bc⟩ := g.reversible.toProbeSum.total b c
  have mo := ap_unique w (ah_add_right w yj yi ji bc) (ap_null w g.origin y)
  exact ap_compat w yi am_refl am_refl (g.cancel bc (an_swap w ab) mo)

/-- The converse to the scalar description. A contact of the area
    with any scalar can be represented on both sides by contact rows. -/
theorem hs_section_realize (w : rw_marked Q e o f M D P)
    (rt : Aligned Q e t) (read : ∀ {x y a}, wa Q e f o x y a → (R x y ↔ Q a t)) :
    hs_sections Q R := by
  have col : ∀ y, ∃ j, ∀ x, R x y ↔ Q x j := by
    intro y
    obtain ⟨i,h⟩ := hs_section_direction w y
    obtain ⟨j,m,_⟩ := am_total w rt i
    refine ⟨j,?_⟩
    intro x
    obtain ⟨a,p⟩ := wa_total w x y
    exact (read p).trans ((h p).2 m).symm
  have row : ∀ x, ∃ i, ∀ y, R x y ↔ Q y i := by
    intro x
    obtain ⟨j,h⟩ := hs_section_reverse w x
    obtain ⟨i,m,_⟩ := am_total w rt j
    refine ⟨i,?_⟩
    intro y
    obtain ⟨a,p⟩ := wa_total w x y
    exact (read p).trans ((h p).2 m).symm
  refine ⟨col,row,?_⟩
  intro x y line h
  obtain ⟨j,xj⟩ := col y
  obtain ⟨i,yi⟩ := row x
  obtain ⟨H,J,p,xy⟩ := rsl_orbit w (fun z => z j ((xj x).mp h))
    (fun z => z i ((yi y).mp h)) line
  obtain ⟨a,ea⟩ := p.1.1 e
  have mul : am_mul Q e o a x y := am_of p ea xy
  have zero := raq_scale_two w (wa_self w x) mul (am_zero_right w (ad_axis w mul))
  exact ra_origin w t ((read zero).mp h)

theorem hs_sections_iff (w : rw_marked Q e o f M D P) :
    hs_sections Q R ↔
      ∃ t, Aligned Q e t ∧ ∀ {x y a}, wa Q e f o x y a → (R x y ↔ Q a t) :=
  ⟨hs_section_scalar w,fun ⟨_,rt,h⟩ => hs_section_realize w rt h⟩

theorem hs_section_family (w : rw_marked Q e o f M D P) (rt : Aligned Q e t) :
    ∃ R, hs_sections Q R ∧ ∀ {x y a}, wa Q e f o x y a → (R x y ↔ Q a t) := by
  let R := fun x y => ∃ a, wa Q e f o x y a ∧ Q a t
  have read : ∀ {x y a}, wa Q e f o x y a → (R x y ↔ Q a t) := by
    intro x y a p
    exact ⟨fun ⟨b,q,h⟩ => (wa_unique w q p t).mp h,fun h => ⟨a,p,h⟩⟩
  exact ⟨R,hs_section_realize w rt read,read⟩

theorem hs_sections_exist (w : rw_marked Q e o f M D P) : ∃ R, hs_sections Q R ∧ ∃ i j, R i j := by
  obtain ⟨R,s,h⟩ := hs_section_family w am_unit
  rcases ag_classify w e with blank|⟨k,ek⟩
  · exact (am_one_live w ((am_is_zero w).mp blank)).elim
  obtain ⟨b,p,_⟩ := ap_total w k e
  have bf := wa_first w (ap_scalar w p.1)
  exact ⟨R,s,b,f,(h bf).mpr ((ap_contact p).mp (w.1 _ _ ek))⟩

/-- Agreement on these contact predicates recovers every ordered
    comparison, even at a single pair of positions. -/
theorem hs_section_link (w : rw_marked Q e o f M D P) :
    ev_link Q x y u v ↔ ∀ R, hs_sections Q R → (R x y ↔ R u v) := by
  obtain ⟨a,p⟩ := wa_total w x y
  obtain ⟨b,q⟩ := wa_total w u v
  constructor
  · intro h R s
    have same := (raq_link w q).mp h
    have back : ev_link Q u v x y := (raq_link w same).mpr q
    exact ⟨h R (hs_section_test w s),back R (hs_section_test w s)⟩
  intro h
  have ab : SameRow Q a b := by
    apply ap_sep w (wa_aligned w p) (wa_aligned w q)
    intro t rt
    obtain ⟨R,s,read⟩ := hs_section_family w (rw_align rt)
    exact (read p).symm.trans ((h R s).trans (read q))
  exact (raq_link w q).mpr (wa_compat w p am_refl am_refl ab)

#print axioms hs_section_direction
#print axioms hs_section_reverse
#print axioms hs_section_realize
#print axioms hs_sections_iff
#print axioms hs_section_family
#print axioms hs_sections_exist
#print axioms hs_section_link
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
