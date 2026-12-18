import RHBallRange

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

variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool}
variable {A B C E F G H I J N R S T U V W Y Z : X}

/-- A normalized entry is unique even at an orthogonal pair. -/
theorem amplitude_unique (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (single : ∀ i j a b, K i j a → K i j b → SameRow Q a b)
    (h : Amplitude Q e o K x y a) (g : Amplitude Q e o K x y b) : a = b := by
  obtain ⟨p,q,t,r,hp,hq,pq,hr,at'⟩ := h
  obtain ⟨s,bt,hs⟩ := amplitude_product w single g hp hq pq
  have rt := am_closed w pq (diagonal_live w hq).1
  have nt := aq_live w pq (diagonal_live w hp).2 (diagonal_live w hq).2
  exact pin (rw_exact pin (ad_axis w bt))
    ((am_cancel w nt (aq_comm w at' rt) (aq_comm w bt rt)).mpr (single _ _ _ _ hr hs))

/-- Normalization of the affine form by the two positive diagonal roots.
    The squared modulus recovers the original pair reading. -/
theorem shell_value (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (read : hs_read Q e o sign e x e y q t)
    (px : ∀ d, hs_pair Q e o sign e x e x d → ro_positive Q e o d)
    (py : ∀ d, hs_pair Q e o sign e y e y d → ro_positive Q e o d) :
    ∃ u, Amplitude Q e o (fun i j => hs_pair Q e o sign e i e j) x y u ∧ NormAt Q e o u t := by
  let U := fun i j => hs_pair Q e o sign e i e j
  let A' := fun i : X => (e,i)
  obtain ⟨i,xx⟩ := hs_total w sign am_unit am_unit x x
  obtain ⟨j,yy⟩ := hs_total w sign am_unit am_unit y y
  obtain ⟨a,xy⟩ := hs_total w sign am_unit am_unit x y
  obtain ⟨p,hp⟩ := diagonal_root w pin (U:=U) (α:=x) ⟨i,xx,px i xx⟩
  obtain ⟨r,hr⟩ := diagonal_root w pin (U:=U) (α:=y) ⟨j,yy,py j yy⟩
  obtain ⟨u,h,_⟩ := amplitude_exists w hp hr xy (hs_axis w xy)
  obtain ⟨v,g,uv⟩ := amplitude_reverse w (A:=A') (sign:=sign) h
  obtain ⟨_,_,n,prod,gram⟩ := amplitude_pair w (A:=A') (sign:=sign) h g
  have nt := gram_unique w pin gram ((gram_read (A₁:=(e,x)) (A₂:=(e,y)) w).mp read).1
  exact ⟨u,h,v,uv,am_move w prod am_refl am_refl (by cases nt; exact am_refl)⟩

theorem norm_cube (w : rw_marked Q e o f M D P)
    (ut : NormAt Q e o u t) (uv : hs_cube Q e o u v) (vn : NormAt Q e o v n) :
    hs_cube Q e o t n := by
  obtain ⟨p,uu,up⟩ := uv
  obtain ⟨m,pm⟩ := scalar_norm w (am_closed w uu (ad_axis w uu))
  exact ⟨m,norm_mul w ut ut uu pm,norm_mul w ut pm up vn⟩

#print axioms amplitude_unique
#print axioms shell_value
#print axioms norm_cube
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
