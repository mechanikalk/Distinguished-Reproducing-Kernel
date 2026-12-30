import RHNorm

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

/-- Invertibility *inside the lattice*. An inverse on the ambient scalar
    axis alone is insufficient. -/
def LatticeUnit (Q : X → X → Prop) (e o i x : X) : Prop :=
  Gaussian Q e o i x ∧ ∃ y, Gaussian Q e o i y ∧ am_mul Q e o x y e

theorem factor_one (w : rw_marked Q e o f M D P) (hx : rc_count Q e o x)
    (hy : rc_count Q e o y) (xy : am_mul Q e o x y e) :
    SameRow Q x e ∧ SameRow Q y e := by
  have nx : ¬ SameRow Q x o := fun h => am_one_live w ((am_zero w xy).mpr (.inl h))
  have ny : ¬ SameRow Q y o := fun h => am_one_live w ((am_zero w xy).mpr (.inr h))
  obtain ⟨a,ha,ax⟩ := (rc_cases hx).resolve_left nx
  obtain ⟨b,ay,_⟩ := am_total w (am_star_axis w (rc_self w ha)) y
  have by' := ad_right w (an_group w) ax ay am_one_left xy
  have ye := ((count_partition w (count_mul w ha hy ay) hy by').resolve_right
    (fun h => ny h.2)).2
  exact ⟨am_congr w (am_one_right w (ad_axis w xy)) xy am_refl (am_rev ye),ye⟩

theorem unit_norm (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (unit : LatticeUnit Q e o i x) : NormAt Q e o x e := by
  obtain ⟨hx,y,hy,xy⟩ := unit
  obtain ⟨a,xa,ha⟩ := gaussian_norm w hi hx
  obtain ⟨b,yb,hb⟩ := gaussian_norm w hi hy
  have ab := norm_mul w xa yb xy ⟨e,am_star_one,am_one_left⟩
  obtain ⟨t,xt,m⟩ := xa
  exact ⟨t,xt,am_move w m am_refl am_refl (factor_one w ha hb ab).1⟩

theorem unit_iff_norm (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hx : Gaussian Q e o i x) : LatticeUnit Q e o i x ↔ NormAt Q e o x e := by
  refine ⟨unit_norm w hi,?_⟩
  rintro ⟨y,xy,m⟩
  exact ⟨hx,y,gaussian_star w hi hx xy,m⟩

theorem unit_neg (w : rw_marked Q e o f M D P)
    (hx : LatticeUnit Q e o i x) (xz : IntrinsicSum Q x z o) :
    LatticeUnit Q e o i z := by
  obtain ⟨h,y,k,xy⟩ := hx
  have g := an_group w
  obtain ⟨v,yv,_⟩ := g.inverse y
  have hz := gaussian_neg w h xz
  have rz := gaussian_axis w hz
  obtain ⟨p,zy,_⟩ := am_total w rz y
  obtain ⟨q,zv,_⟩ := am_total w rz v
  have ep := ad_right w g xz xy zy am_zero_left
  have pq := ag_distrib w yv zy zv (am_zero_right w rz)
  exact ⟨hz,v,gaussian_neg w k yv,
    am_move w zv am_refl am_refl (an_unique w pq (an_swap w ep))⟩

theorem unit_move (w : rw_marked Q e o f M D P)
    (hx : LatticeUnit Q e o i x) (xz : SameRow Q x z) : LatticeUnit Q e o i z := by
  obtain ⟨h,y,k,xy⟩ := hx
  exact ⟨gaussian_move w h xz,y,k,am_move w xy xz am_refl am_refl⟩

/-- No other scalar, including a nonintegral phase, has a lattice inverse
    while itself belonging to the lattice. -/
theorem four_units (w : rw_marked Q e o f M D P) (hi : Turn Q e o i) (z : X) :
    LatticeUnit Q e o i z ↔
      SameRow Q e z ∨ IntrinsicSum Q e z o ∨ SameRow Q i z ∨ IntrinsicSum Q i z o := by
  constructor
  · intro unit
    have norm := unit_norm w hi unit
    obtain ⟨x,y,u,hx,hy,iy,xu⟩ := unit.1
    obtain ⟨a,xx,_⟩ := am_total w (am_star_axis w (whole_real w hx)) x
    obtain ⟨b,yy,_⟩ := am_total w (am_star_axis w (whole_real w hy)) y
    obtain ⟨c,ab⟩ := (an_group w).reversible.toProbeSum.total a b
    have ce := norm_unique w (norm_squares w hi hx hy iy xu xx yy ab).1 norm
    rcases count_partition w (whole_square w hx xx) (whole_square w hy yy)
        ((ag_rows w am_refl am_refl ce).mp ab) with ⟨ao,be⟩|⟨ae,bo⟩
    · have xo := ((am_zero w xx).mp ao).elim id id
      have uz := (rc_add_zero w xo).mp (an_swap w xu)
      have ri := ad_axis w iy
      rcases an_order_two w (am_move w yy am_refl am_refl be) with ey|ey
      · exact .inr (.inr (.inl (am_trans (am_congr w (am_one_right w ri) iy am_refl ey) uz)))
      have iz := ag_distrib w ey (am_one_right w ri) iy (am_zero_right w ri)
      exact .inr (.inr (.inr ((ag_rows w am_refl uz am_refl).mp iz)))
    have yo := ((am_zero w yy).mp bo).elim id id
    have xz := (rc_add_zero w ((am_zero w iy).mpr (.inr yo))).mp xu
    rcases an_order_two w (am_move w xx am_refl am_refl ae) with ex|ex
    · exact .inl (am_trans ex xz)
    exact .inr (.inl ((ag_rows w am_refl xz am_refl).mp ex))
  have h := gaussian_real w hi (.inl (count_one w))
  have one : LatticeUnit Q e o i e := ⟨h,e,h,am_one_left⟩
  obtain ⟨j,_,ij,_,_⟩ := am_star_total w (turn_axis w hi)
  have turn := (unit_iff_norm w hi (gaussian_turn w hi)).mpr ⟨j,ij,(turn_star w hi ij).2⟩
  rintro (ez|ez|iz|iz)
  · exact unit_move w one ez
  · exact unit_neg w one ez
  · exact unit_move w turn iz
  exact unit_neg w turn iz

/-- Factorisations of the second count are trivial, without an external
    natural number type or any unique factorisation principle. -/
theorem factor_two (w : rw_marked Q e o f M D P) (hx : rc_count Q e o x)
    (hy : rc_count Q e o y) (two : IntrinsicSum Q e e z) (xy : am_mul Q e o x y z) :
    SameRow Q x e ∨ SameRow Q y e := by
  have nz := roc_live w (count_one w) two
  have nx : ¬ SameRow Q x o := fun h => nz ((am_zero w xy).mpr (.inl h))
  have ny : ¬ SameRow Q y o := fun h => nz ((am_zero w xy).mpr (.inr h))
  obtain ⟨a,ha,ax⟩ := (rc_cases hx).resolve_left nx
  obtain ⟨b,hb,by'⟩ := (rc_cases hy).resolve_left ny
  obtain ⟨p,ay,_⟩ := am_total w (am_star_axis w (rc_self w ha)) y
  have py := ad_right w (an_group w) ax ay am_one_left xy
  obtain ⟨q,pb⟩ := (an_group w).reversible.toProbeSum.total p b
  have qe := rc_injective w ((rc_add_step w by' pb).mp py) two am_refl
  rcases count_partition w (count_mul w ha hy ay) hb
      ((ag_rows w am_refl am_refl qe).mp pb) with ⟨po,_⟩|⟨_,bo⟩
  · have ao := ((am_zero w ay).mp po).resolve_right ny
    exact .inl (am_rev ((rc_add_zero w ao).mp (an_swap w ax)))
  exact .inr (am_rev ((rc_add_zero w bo).mp (an_swap w by')))

/-- A Gaussian atom is a nonzero nonunit with no factorisation into
    two nonunits in the same lattice. -/
def Atom (Q : X → X → Prop) (e o i z : X) : Prop :=
  Gaussian Q e o i z ∧ (¬ SameRow Q z o) ∧ (¬ LatticeUnit Q e o i z) ∧
  ∀ x y, Gaussian Q e o i x → Gaussian Q e o i y →
    am_mul Q e o x y z → LatticeUnit Q e o i x ∨ LatticeUnit Q e o i y

theorem norm_two_atom (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hz : Gaussian Q e o i z) (two : IntrinsicSum Q e e n)
    (zn : NormAt Q e o z n) : Atom Q e o i z := by
  have nz := roc_live w (count_one w) two
  refine ⟨hz,fun zo => nz ((norm_zero w zn).mpr zo),?_,?_⟩
  · intro unit
    have ne := norm_unique w zn (unit_norm w hi unit)
    exact am_one_live w (rc_injective w two
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 ne)
  intro x y hx hy xy
  obtain ⟨a,xa,ha⟩ := gaussian_norm w hi hx
  obtain ⟨b,yb,hb⟩ := gaussian_norm w hi hy
  rcases factor_two w ha hb two (norm_mul w xa yb xy zn) with ae|be
  · obtain ⟨t,xt,m⟩ := xa
    exact .inl ((unit_iff_norm w hi hx).mpr ⟨t,xt,am_move w m am_refl am_refl ae⟩)
  obtain ⟨t,yt,m⟩ := yb
  exact .inr ((unit_iff_norm w hi hy).mpr ⟨t,yt,am_move w m am_refl am_refl be⟩)

/-- The first Gaussian atom is constructed from the two generators. -/
theorem first_atom (w : rw_marked Q e o f M D P) (hi : Turn Q e o i) :
    ∃ z n, IntrinsicSum Q e i z ∧ IntrinsicSum Q e e n ∧
      NormAt Q e o z n ∧ Atom Q e o i z := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨z,ei⟩ := plus e i
  obtain ⟨n,ee⟩ := plus e e
  have one : Whole Q e o e := .inl (count_one w)
  have ie := am_one_right w (turn_axis w hi)
  have zn := (norm_squares w hi one one ie ei am_one_left am_one_left ee).1
  exact ⟨z,n,ei,ee,zn,norm_two_atom w hi ⟨e,e,i,one,one,ie,ei⟩ ee zn⟩

#print axioms factor_one
#print axioms unit_norm
#print axioms unit_iff_norm
#print axioms unit_neg
#print axioms unit_move
#print axioms four_units
#print axioms factor_two
#print axioms norm_two_atom
#print axioms first_atom
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
