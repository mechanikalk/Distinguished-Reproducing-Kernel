import ReleaseReturn
/-!
For a rational inverse temperature β = 2a/b with a ≥ b > 0, write the
relative Boltzmann weight using the equation d^a w^b = 1. The diagonal
d is at least one. The order argument below proves w d ≤ 1 in the norm
cone, without requiring the cone to compare every two scalars.
-/
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Temperature
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Plus Times Power)
open PencilMoves (product_axis zero_axis)

variable {X : Type} {Q : X → X → Prop}
variable {e f o d w x y z u v : X} {a b n : Nat}

theorem rational_nonnegative (p : Spine Q e f o) (ab : Abelian Q e f)
    (sx : SquareValue Q e f x) (pow : Power Q e f x n y) : SquareValue Q e f y := by
  induction n generalizing y with
  | zero =>
    obtain ⟨_,rfl⟩ := pow
    exact unit_square p
  | succ _ ih =>
    obtain ⟨_,prev,m⟩ := pow
    exact square_product p (unit_central ab) (ih prev) sx m

theorem rational_prefix (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (sd : SquareValue Q e f d) (lo : NormBelow Q e f e d)
    (ba : b ≤ a) (pow : Power Q e f d a u) :
    ∃ t, Power Q e f d b t ∧ NormBelow Q e f t u := by
  induction ba generalizing u with
  | refl => exact ⟨u,pow,norm_refl p (norm_square_fixed p (rational_nonnegative p ab sd pow)).1⟩
  | step _ ih =>
    obtain ⟨_,prev,m⟩ := pow
    obtain ⟨t,pr,le⟩ := ih prev
    have up := norm_mul p (unit_central ab) (rational_nonnegative p ab sd prev)
      (p.unit_right (product_axes m).1) m lo
    exact ⟨t,pr,norm_trans p anc le up⟩

theorem rational_product (p : Spine Q e f o) (ab : Abelian Q e f)
    (wd : Times Q e f w d z) (hd : Power Q e f d n u) (hw : Power Q e f w n v)
    (uv : Times Q e f u v x) : Power Q e f z n x := by
  induction n generalizing u v x with
  | zero =>
    obtain ⟨_,rfl⟩ := hd
    obtain ⟨_,rfl⟩ := hw
    exact ⟨product_axis wd,p.incidence.rays.single uv (p.unit_right (product_axes uv).1)⟩
  | succ _ ih =>
    obtain ⟨_,hd',ud⟩ := hd
    obtain ⟨_,hw',vw⟩ := hw
    obtain ⟨t,prev⟩ := p.product (product_axes ud).1 (product_axes vw).1
    obtain ⟨s,aux⟩ := p.product (product_axis vw) (product_axes ud).2
    exact ⟨t,ih hd' hw' prev,p.associate prev (mul_chain p vw wd aux)
      (mul_chain p ud (ab aux) uv)⟩

/-- A positive geometric sum s satisfies s+z^(n+1) = 1+s z. -/
theorem rational_geometric (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (sz : SquareValue Q e f z) (pow : Power Q e f z (n+1) v) :
    ∃ s t c, SquareValue Q e f s ∧ (¬ Origin Q s) ∧ Times Q e f s z t ∧
      Plus Q e f s v c ∧ Plus Q e f e t c := by
  have ops := Seed.moves p.incidence p.moves
  have re : Radial Q e e := .inl rfl
  have rz := (norm_square_fixed p sz).1
  induction n generalizing v with
  | zero =>
    obtain ⟨_,⟨_,rfl⟩,m⟩ := pow
    obtain rfl := p.incidence.rays.single m (p.unit_left rz)
    obtain ⟨c,inc⟩ := ops.sum_exists p.origin re rz
    exact ⟨_,_,c,unit_square p,p.unit,p.unit_left rz,inc,inc⟩
  | succ _ ih =>
    obtain ⟨y,py,yz⟩ := pow
    obtain ⟨s,t,c,ss,ns,sz',sy,et⟩ := ih py
    have sy' := rational_nonnegative p ab sz py
    obtain ⟨t',cz⟩ := p.product sy.1 rz
    obtain ⟨c',cv⟩ := ops.sum_exists p.origin sy.1 (product_axis yz)
    exact ⟨c,t',c',square_sum p anc ss sy' sy,norm_sum_live p ss sy' ns sy,
      cz,cv,add_chain p et (p.right_dist sy sz' yz cz) cv⟩

/-- Reflection of the upper bound by a positive integer power. -/
theorem rational_reflect (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (sz : SquareValue Q e f z) (hn : 1 ≤ n) (pow : Power Q e f z n v)
    (le : NormBelow Q e f v e) : NormBelow Q e f z e := by
  cases n with
  | zero => cases hn
  | succ n =>
    obtain ⟨s,t,c,ss,ns,sz',sv,et⟩ := rational_geometric p anc ab sz pow
    have ops := Seed.moves p.incidence p.moves
    have rs := (product_axes sz').1
    obtain ⟨_,se⟩ := ops.sum_exists p.origin (b:=e) rs (.inl rfl)
    have cs := (norm_add_iff p sv se).mpr le
    have ts := (norm_add_iff p et (ops.commute p.origin se)).mp cs
    exact (norm_mul_iff p (unit_central ab) ss ns sz' (p.unit_right rs)).mp ts

theorem rational_envelope (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (sd : SquareValue Q e f d) (sw : SquareValue Q e f w)
    (lo : NormBelow Q e f e d) (ba : b ≤ a) (hb : 1 ≤ b)
    (hd : Power Q e f d a u) (hw : Power Q e f w b v) (balance : Times Q e f u v e) :
    ∀ z, Times Q e f w d z → NormBelow Q e f z e := by
  intro z wd
  obtain ⟨t,ht,tu⟩ := rational_prefix p anc ab sd lo ba hd
  have rt := (norm_square_fixed p (rational_nonnegative p ab sd ht)).1
  obtain ⟨x,tv⟩ := p.product rt (product_axes balance).2
  have le := norm_mul p (unit_central ab) (rational_nonnegative p ab sw hw)
    (ab tv) (ab balance) tu
  exact rational_reflect p anc ab (square_product p (unit_central ab) sw sd wd) hb
    (rational_product p ab wd ht hw tv) le

#print axioms rational_nonnegative
#print axioms rational_prefix
#print axioms rational_product
#print axioms rational_geometric
#print axioms rational_reflect
#print axioms rational_envelope
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Temperature
