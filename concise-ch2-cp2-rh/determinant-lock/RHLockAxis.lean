import RHLockOps
import RHTraceSelection

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.Lock
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open TracePivot

variable {X : Type} {Q M D P : X → X → Prop} {e o f x y z : X}
variable {w : rw_marked Q e o f M D P} {a b : Scalar w}

local infix:50 " ≐ " => TracePivot.eqv
local infixl:70 " *ᵣ " => TracePivot.mul

/-- Take all names related by the recovered adjoint to a name of the input.
    No choice of a representative is required. -/
def conjugate (a : Scalar w) : Scalar w where
  name y := ∃ x, a.name x ∧ am_star Q e o x y
  total := by
    obtain ⟨x,hx⟩ := a.total
    obtain ⟨y,_,xy,_⟩ := am_star_total w (a.axis hx)
    exact ⟨y,x,hx,xy⟩
  axis := by
    rintro _ ⟨_,_,xy⟩
    exact am_star_axis w (am_star_rev w xy)
  single := by
    rintro _ _ ⟨_,i,h⟩ ⟨_,j,k⟩
    exact am_star_congr w h k (a.single i j)

theorem conjugate_name (hx : a.name x) (xy : am_star Q e o x y) :
    (conjugate a).name y := ⟨x,hx,xy⟩

theorem conjugate_congr (h : a ≐ b) : conjugate a ≐ conjugate b := by
  rintro _ _ ⟨x,i,s⟩ ⟨y,j,t⟩
  exact am_star_congr w s t (h x y i j)

theorem conjugate_twice (a : Scalar w) : conjugate (conjugate a) ≐ a := by
  obtain ⟨x,i⟩ := a.total
  obtain ⟨_,_,xy,yx,_⟩ := am_star_total w (a.axis i)
  exact witness (conjugate_name (conjugate_name i xy) yx) i am_refl

theorem conjugate_mul (a b : Scalar w) :
    conjugate (a *ᵣ b) ≐ conjugate a *ᵣ conjugate b := by
  obtain ⟨x,i⟩ := a.total
  obtain ⟨y,j⟩ := b.total
  obtain ⟨z,xy,_⟩ := am_total w (a.axis i) y
  obtain ⟨u,ru,xu,_⟩ := am_star_total w (a.axis i)
  obtain ⟨v,_,yv,_⟩ := am_star_total w (b.axis j)
  obtain ⟨_,uv,_⟩ := am_total w ru v
  exact witness (conjugate_name (times i j xy) (ac_star_product w xu yv xy uv))
    (times (conjugate_name i xu) (conjugate_name j yv) uv) am_refl

/-- The scalar operations for the determinant calculation come from
    the same recovered axis as the trace and principal-minor proofs. -/
def recovered (w : rw_marked Q e o f M D P) : Ops (Scalar w) where
  same := TracePivot.eqv
  zero := TracePivot.zero w
  one := TracePivot.unit w
  add := TracePivot.add
  sub := TracePivot.sub
  mul := TracePivot.mul
  bar := conjugate
  refl := TracePivot.refl
  symm := TracePivot.rev
  trans := TracePivot.chain
  ac := TracePivot.ac
  sc := TracePivot.sc
  mc := TracePivot.mc
  bc := conjugate_congr
  mu := TracePivot.mu
  mz := TracePivot.mz
  az := TracePivot.az
  za := TracePivot.za
  sz := TracePivot.sub_zero
  ma := TracePivot.ma
  comm := TracePivot.mcomm
  dist := TracePivot.distribute
  diff := TracePivot.mul_sub
  invol := conjugate_twice
  bmul := conjugate_mul
  bone := witness (conjugate_name (unit_rep w) am_star_one) (unit_rep w) am_refl
  bzero := witness (conjugate_name (zero_rep w) am_star_zero) (zero_rep w) am_refl

theorem phase_iff (hz : a.name z) : phase (recovered w) a ↔ NormAt Q e o z e := by
  change (a *ᵣ conjugate a ≐ unit w) ↔ _
  constructor
  · intro h
    obtain ⟨y,_,zy,_⟩ := am_star_total w (a.axis hz)
    obtain ⟨t,p,_⟩ := am_total w (a.axis hz) y
    have eq := h t e (times hz (conjugate_name hz zy) p) (unit_rep w)
    exact ⟨y,zy,am_move w p am_refl am_refl eq⟩
  rintro ⟨_,zy,p⟩
  exact witness (times hz (conjugate_name hz zy) p) (unit_rep w) am_refl

theorem sixth_iff (hz : a.name z) :
    sixth (recovered w) a ≐ unit w ↔ MuSix Q e o z := by
  have named {t : X} (h : hs_cube Q e o z t) : (cube (recovered w) a).name t := by
    obtain ⟨_,zz,p⟩ := h
    exact times hz (times hz hz zz) p
  constructor
  · intro h
    obtain ⟨k,zz,_⟩ := am_total w (a.axis hz) z
    obtain ⟨t,zt,_⟩ := am_total w (a.axis hz) k
    have cp : hs_cube Q e o z t := ⟨k,zz,zt⟩
    have ht := named cp
    obtain ⟨u,tt,_⟩ := am_total w ((cube (recovered w) a).axis ht) t
    exact ⟨t,cp,am_move w tt am_refl am_refl (h u e (times ht ht tt) (unit_rep w))⟩
  rintro ⟨_,cp,tt⟩
  exact witness (times (named cp) (named cp) tt) (unit_rep w) am_refl

/-- The original sixth-root test already implies norm one on this axis. -/
theorem root_iff (hz : a.name z) : root (recovered w) a ↔ MuSix Q e o z :=
  ⟨fun h => (sixth_iff hz).mp h.2,
   fun h => ⟨(phase_iff hz).mpr (sixth_norm w h),(sixth_iff hz).mpr h⟩⟩

#print axioms conjugate
#print axioms conjugate_name
#print axioms conjugate_congr
#print axioms conjugate_twice
#print axioms conjugate_mul
#print axioms recovered
#print axioms phase_iff
#print axioms sixth_iff
#print axioms root_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.Lock
