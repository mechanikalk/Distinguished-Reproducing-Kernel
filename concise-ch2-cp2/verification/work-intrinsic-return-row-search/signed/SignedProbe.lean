import SignedMatch

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}

/-- Equal readings against a common probe kill the difference. -/
theorem hs_probe_difference (w : rw_marked Q e o f M D P)
    (xd : IntrinsicSum Q x d z) (xy : ap_value Q e o x y a) (zy : ap_value Q e o z y a) :
    ap_value Q e o d y o := by
  obtain ⟨b,dy,_⟩ := ap_total w d y
  have g := an_group w
  obtain ⟨_,ab⟩ := g.reversible.toProbeSum.total a b
  have eq := ap_unique w (ap_add w xy dy xd ab) zy
  exact ap_compat w dy am_refl am_refl (g.cancel ab (g.reversible.toProbeSum.zero g.origin a).2 eq)

/-- A repeated Gram row determines the same point, by anisotropy of
    the plane. There is no nonzero requirement on either point. -/
theorem hs_probe_identify (w : rw_marked Q e o f M D P)
    (xx : ap_value Q e o x x a) (yx : ap_value Q e o y x a)
    (xy : ap_value Q e o x y b) (yy : ap_value Q e o y y b) : SameRow Q x y := by
  have g := an_group w
  obtain ⟨d,xd⟩ := g.reversible.onto x y
  have dx := hs_probe_difference w xd xx yx
  have dy := hs_probe_difference w xd xy yy
  have dd := hs_probe_difference w xd (ap_swap w dx am_star_zero) (ap_swap w dy am_star_zero)
  have eq := (ah_anisotropic w dd).mp am_refl
  exact g.single (g.reversible.toProbeSum.zero g.origin x).2 ((ag_rows w am_refl eq am_refl).mp xd)

/-- The three real readings on x and its double force the corresponding
    images to be a point and its own double. No action on sums is assumed. -/
theorem hs_force_double (w : rw_marked Q e o f M D P)
    (xz : IntrinsicSum Q x x z) (hx : hs_match (ac_compact Q e o) (ac_partner Q e o) x x u u)
    (hz : hs_match (ac_compact Q e o) (ac_partner Q e o) z z p p) (hm : hs_match (ac_compact Q e o) (ac_partner Q e o) z x p u) :
    IntrinsicSum Q u u p := by
  have g := an_group w
  obtain ⟨a,xx,_⟩ := ap_total w x x
  obtain ⟨b,aa⟩ := g.reversible.toProbeSum.total a a
  obtain ⟨c,bb⟩ := g.reversible.toProbeSum.total b b
  have sa := ah_symmetric w xx xx
  have sb := ap_star_add w sa sa aa aa
  have sc := ap_star_add w sb sb bb bb
  have zx := ap_add w xx xx xz aa
  have zz := ah_add_right w zx zx xz bb
  have uu := hs_match_real w xx sa hx
  have pu := hs_match_real w zx sb hm
  have pp := hs_match_real w zz sc hz
  obtain ⟨t,ut⟩ := g.reversible.toProbeSum.total u u
  have tu := ap_add w uu uu ut aa
  have tt := ah_add_right w tu tu ut bb
  have pt := ah_add_right w pu pu ut bb
  have tp := ap_swap w pt sc
  exact (ag_rows w am_refl am_refl (hs_probe_identify w tt pt tp pp)).mp ut

/-- Five positions of the two tables suffice. The second copy of x
    is derived in the target solely from the three Gram positions. -/
theorem hs_five_cells (w : rw_marked Q e o f M D P)
    (xz : IntrinsicSum Q x x z) (hx : hs_match (ac_compact Q e o) (ac_partner Q e o) x x u u)
    (hz : hs_match (ac_compact Q e o) (ac_partner Q e o) z z p p) (hm : hs_match (ac_compact Q e o) (ac_partner Q e o) z x p u)
    (h : hs_match (ac_compact Q e o) (ac_partner Q e o) x y u v) (k' : hs_match (ac_compact Q e o) (ac_partner Q e o) z y p v) :
    ap_value Q e o x y a ↔ ap_value Q e o u v a := by
  have up := hs_force_double w xz hx hz hm
  refine ⟨fun xy => hs_match_twice w xy xz up h k',?_⟩
  intro uv
  obtain ⟨_,xy,_⟩ := ap_total w x y
  exact ap_compat w xy am_refl am_refl (ap_unique w (hs_match_twice w xy xz up h k') uv)

/-- A relation defined at every input supplies the doubled probe.
    Testing both tables forces the complete plane pairing. -/
theorem hs_whole_pair (w : rw_marked Q e o f M D P) {R : X → X → Prop}
    (all : ∀ x, ∃ u, R x u)
    (matchings : ∀ {x y u v}, R x u → R y v → hs_match (ac_compact Q e o) (ac_partner Q e o) x y u v)
    (xu : R x u) (yv : R y v) : ap_value Q e o x y a ↔ ap_value Q e o u v a := by
  obtain ⟨z,xz⟩ := (an_group w).reversible.toProbeSum.total x x
  obtain ⟨p,zp⟩ := all z
  exact hs_five_cells w xz (matchings xu xu) (matchings zp zp) (matchings zp xu)
    (matchings xu yv) (matchings zp yv)

#print axioms hs_probe_difference
#print axioms hs_probe_identify
#print axioms hs_force_double
#print axioms hs_five_cells
#print axioms hs_whole_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
