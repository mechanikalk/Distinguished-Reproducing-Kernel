import TempCooling
/-! Shell comparisons use integer powers only. They apply even in a
    recovered scalar line where the weight lacks a b-th root. -/
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Temperature
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Plus Times Power)
open PencilMoves (product_axis zero_axis)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)

variable {X : Type} {Q : X → X → Prop}
variable {e f o d j h x y z u v t m : X} {a b n : Nat}

theorem tail_monotone (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (sx : SquareValue Q e f x) (sy : SquareValue Q e f y) (xy : NormBelow Q e f x y)
    (px : Power Q e f x n u) (py : Power Q e f y n v) : NormBelow Q e f u v := by
  induction n generalizing u v with
  | zero =>
    obtain ⟨_,rfl⟩ := px
    obtain ⟨_,rfl⟩ := py
    exact norm_refl p (.inl rfl)
  | succ _ ih =>
    obtain ⟨_,lx,ux⟩ := px
    obtain ⟨_,ly,vy⟩ := py
    obtain ⟨_,uy⟩ := p.product (product_axes ux).1 (product_axes vy).2
    exact norm_trans p anc
      (norm_mul p (unit_central ab) (rational_nonnegative p ab sx lx) ux uy xy)
      (norm_mul p (unit_central ab) sy (ab uy) (ab vy) (ih lx ly))

/-- If a > b and j ≤ d, then (m j)^b < d^a once d > m^b. -/
theorem tail_cool (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (sd : SquareValue Q e f d) (sj : SquareValue Q e f j)
    (ed : NormBelow Q e f e d) (ba : b < a) (jd : NormBelow Q e f j d)
    (mk : Mark Q e m) (pm : Power Q e f m b t) (lt : NormLess Q e t d)
    (mj : Times Q e f m j z) (pz : Power Q e f z b v) (pd : Power Q e f d a u) :
    NormLess Q e v u := by
  have cent : NormsCentral Q e f := unit_central ab
  have sm := Growth.nonnegative p anc mk
  obtain ⟨q,⟨k,pk,kd⟩,le⟩ := rational_prefix p anc ab sd ed (show b+1 ≤ a from ba) pd
  have sk := rational_nonnegative p ab sd pk
  obtain ⟨_,⟨_,rfl⟩,ek⟩ := rational_prefix p anc ab sd ed (Nat.zero_le b) pk
  have nk := above_unit p ek
  obtain ⟨l,kt⟩ := p.product (product_axes kd).1
    (norm_square_fixed p (rational_nonnegative p ab sm pm)).1
  have low := norm_mul p cent sk kt kd ((norm_test p anc _ _).mp lt.1)
  have gap : l≠q := fun eq => lt.2 (PencilMoves.cancel_factor p.incidence.rays nk (eq ▸ kt) kd)
  have up := norm_strict_left p anc ⟨(norm_test p anc _ _).mpr low,gap⟩ le
  obtain ⟨_,md⟩ := p.product mk.radial (product_axes kd).2
  have mono := tail_monotone p anc ab (square_product p cent sm sj mj)
    (square_product p cent sm sd md) (norm_mul p cent sm mj md jd)
    pz (rational_product p ab md pk pm kt)
  exact norm_strict_right p anc mono up

/-- If a ≤ b and d ≤ 2 j, then d^a ≤ (2 j)^b. -/
theorem tail_hot (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (sd : SquareValue Q e f d) (sj : SquareValue Q e f j)
    (ed : NormBelow Q e f e d) (ha : a ≤ b) (two : Plus Q e f e e m)
    (jj : Plus Q e f j j h) (dh : NormBelow Q e f d h)
    (mj : Times Q e f m j z) (pz : Power Q e f z b v) (pd : Power Q e f d a u) :
    NormBelow Q e f u v := by
  have ej := p.unit_left (product_axes mj).2
  obtain rfl := p.incidence.single p.moves jj (p.right_dist two ej ej mj)
  obtain ⟨k,pk,_,_⟩ := powers p (norm_square_fixed p sd).1 b
  obtain ⟨_,pi,le⟩ := rational_prefix p anc ab sd ed ha pk
  obtain ⟨_,_,_,only⟩ := powers p (norm_square_fixed p sd).1 a
  obtain rfl := (only _ pi).trans (only _ pd).symm
  exact norm_trans p anc le (tail_monotone p anc ab sd (square_sum p anc sj sj jj) dh pk pz)

#print axioms tail_monotone
#print axioms tail_cool
#print axioms tail_hot
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Temperature
