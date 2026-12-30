import BXzBase

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B E J : X}

/-- Dividing the coordinate by a factor missed by the prime, then
    reducing the quotient, supplies a preimage on the grid. -/
theorem bxz_grid_pre (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (ha : rc_count Q e o a) (pa : ¬ CountDvd Q e o p a) (hu : rc_count Q e o u) :
    ∃ x t, rc_count Q e o x ∧ Smaller Q e o x p ∧
      am_mul Q e o a x t ∧ BVAt Q e o p t u := by
  have na : ¬ SameRow Q a o := fun ao => pa (cd_zero w hp.1 ao)
  obtain ⟨q,axis,_,_,aq,_⟩ := am_inverse w (cd_axis w ha) na
  obtain ⟨v,qu,_⟩ := am_total w axis u
  have av := bhc_assoc w aq qu am_one_left
  obtain ⟨x,hx,xp,vx⟩ := bv_reduce w hp ha pa (.inl hu) av
  obtain ⟨t,_,ax⟩ := cd_mul w ha hx
  obtain ⟨k,tk,nk⟩ := bv_mul w hp (.inl ha) (.inl hx) (bv_equal w hp am_refl) vx av ax
  obtain ⟨l,kl,_⟩ := (an_group w).inverse k
  exact ⟨x,t,hx,xp,ax,l,ro_back w tk kl,
    bv_null_diff w hp nk (bv_blank w (bv_equal w hp am_refl)) kl⟩

/-- Two reduced coordinates whose scaled readings agree already
    agree. The difference clears by the same factor. -/
theorem bxz_grid_cancel (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (ha : rc_count Q e o a) (pa : ¬ CountDvd Q e o p a)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (xp : Smaller Q e o x p) (yp : Smaller Q e o y p)
    (ax : am_mul Q e o a x u) (ay : am_mul Q e o a y v)
    (ui : BVAt Q e o p u i) (vj : BVAt Q e o p v j)
    (ij : SameRow Q i j) : SameRow Q x y := by
  obtain ⟨z,xz⟩ := (an_group w).reversible.onto x y
  obtain ⟨t,az,_⟩ := am_total w (cd_axis w ha) z
  have nt := bv_blank w (bv_diff w hp ui (bv_at_move w vj am_refl (am_rev ij))
    (ag_distrib w xz ax az ay) ((an_group w).reversible.toProbeSum.zero (ra_origin w) i).2)
  have hz := bpo_diff w (.inl hy) (.inl hx) (an_swap w xz)
  have nz := (bcv_null_factors w hp (.inl ha) hz az nt).resolve_left
    (fun null => pa (bp_even_count w hp ha ((bcv_null w hp (.inl ha)).mp null)))
  exact bv_unique w hp hx hy xp yp ⟨z,xz,nz⟩ (bv_equal w hp am_refl)

/-- A hit at one cell is equivalent to a hit at the scaled cell.
    Both implications use the same sixth power on the actual error. -/
theorem bxz_grid_hit (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hE : Whole Q e o E) (hJ : Whole Q e o J)
    (ch : BXzScale Q e o A B E J r a b c d)
    (hp : CountPrime Q e o p) (hd : rc_count Q e o d) (pd : ¬ CountDvd Q e o p d)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (xp : Smaller Q e o x p) (yp : Smaller Q e o y p)
    (cell : BQCell Q e o p i x y) (ax : am_mul Q e o a x u) (by' : am_mul Q e o b y v)
    (image : BVCell Q e o p u v j) : BUHit Q e o A B p i ↔ BUHit Q e o E J p j := by
  have old : BVCell Q e o p x y i :=
    ⟨x,y,cell,xp,yp,bv_equal w hp am_refl,bv_equal w hp am_refl⟩
  obtain ⟨z,hz,err⟩ := bu_error w hA hB (.inl hx) (.inl hy)
  obtain ⟨t,dz,_⟩ := am_total w (cd_axis w hd) z
  have scaled := bxz_error w ch ax by' dz err
  constructor
  · intro hit
    have nz := bgd_hit w hA hB hp old hit err
    exact bor_hit w hE hJ hp scaled (bv_null_scale w (.inl hd) nz dz) image
  intro hit
  have nt := bgd_hit w hE hJ hp image hit scaled
  have nz := (bcv_null_factors w hp (.inl hd) hz dz nt).resolve_left
    (fun null => pd (bp_even_count w hp hd ((bcv_null w hp (.inl hd)).mp null)))
  exact bor_hit w hA hB hp err nz old

#print axioms bxz_grid_pre
#print axioms bxz_grid_cancel
#print axioms bxz_grid_hit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
