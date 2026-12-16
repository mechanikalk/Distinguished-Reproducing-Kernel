import TempEscape

/-! On the hot side, a power balance gives w d ≥ 1. On the cold side,
    m w d is strictly below one as soon as d has passed the mark m^b.
    The inequalities refer to the norm cone throughout. -/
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
variable {e f o d w x y z u v t m : X} {a b n : Nat}

theorem rational_lower_reflect (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (sz : SquareValue Q e f z) (hn : 1 ≤ n) (pow : Power Q e f z n v)
    (le : NormBelow Q e f e v) : NormBelow Q e f e z := by
  cases n with
  | zero => cases hn
  | succ n =>
    obtain ⟨s,t,c,ss,ns,sz',sv,et⟩ := rational_geometric p anc ab sz pow
    have ops := Seed.moves p.incidence p.moves
    have rs := (product_axes sz').1
    obtain ⟨_,se⟩ := ops.sum_exists p.origin (b:=e) rs (.inl rfl)
    have sc := (norm_add_iff p se sv).mpr le
    have st := (norm_add_iff p (ops.commute p.origin se) et).mp sc
    exact (norm_mul_iff p (unit_central ab) ss ns (p.unit_right rs) sz').mp st

theorem rational_strict_reflect (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (sz : SquareValue Q e f z) (hn : 1 ≤ n) (pow : Power Q e f z n v)
    (lt : NormLess Q e v e) : NormLess Q e z e := by
  have le := rational_reflect p anc ab sz hn pow ((norm_test p anc _ _).mp lt.1)
  refine ⟨(norm_test p anc _ _).mpr le,?_⟩
  intro eq
  subst z
  have one : Power Q e f e n e := by
    clear hn pow
    induction n with
    | zero => exact ⟨.inl rfl,rfl⟩
    | succ _ ih => exact ⟨e,ih,p.unit_left (.inl rfl)⟩
  obtain ⟨_,_,_,unique⟩ := powers p (d:=e) (.inl rfl) n
  exact lt.2 ((unique v pow).trans (unique e one).symm)

/-- At β = 2a/b ≤ 2, d w is at least one. -/
theorem rational_hot (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (sd : SquareValue Q e f d) (sw : SquareValue Q e f w)
    (lo : NormBelow Q e f e d) (hb : 1 ≤ b)
    (hd : Power Q e f d a u) (hw : Power Q e f w b v) (balance : Times Q e f u v e)
    (ha : a ≤ b) : ∀ z, Times Q e f w d z → NormBelow Q e f e z := by
  intro z wd
  obtain ⟨t,ht,rt,_⟩ := powers p (norm_square_fixed p sd).1 b
  obtain ⟨u',hu,le⟩ := rational_prefix p anc ab sd lo ha ht
  obtain ⟨_,_,_,unique⟩ := powers p (norm_square_fixed p sd).1 a
  obtain rfl := (unique u' hu).trans (unique u hd).symm
  obtain ⟨_,tv⟩ := p.product rt (product_axes balance).2
  have ex := norm_mul p (unit_central ab) (rational_nonnegative p ab sw hw)
    (ab balance) (ab tv) le
  exact rational_lower_reflect p anc ab (square_product p (unit_central ab) sw sd wd) hb
    (rational_product p ab wd ht hw tv) ex

/-- At β = 2a/b > 2 the factor d w falls below 1/m once d > m^b.
    This multiplicative form also covers the zero mark. -/
theorem rational_cool (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (sd : SquareValue Q e f d) (sw : SquareValue Q e f w)
    (lo : NormBelow Q e f e d) (hb : 1 ≤ b)
    (hd : Power Q e f d a u) (hw : Power Q e f w b v) (balance : Times Q e f u v e)
    (ha : b < a) (mk : Mark Q e m) (hm : Power Q e f m b t) (lt : NormLess Q e t d) :
    ∀ z h, Times Q e f w d z → Times Q e f m z h → NormLess Q e h e := by
  intro z h wd mz
  obtain ⟨y,⟨k,hk,kd⟩,yu⟩ := rational_prefix p anc ab sd lo (show b+1 ≤ a from ha) hd
  obtain ⟨r,kv⟩ := p.product (product_axes kd).1 (product_axes balance).2
  obtain ⟨c,yv⟩ := p.product (product_axis kd) (product_axes balance).2
  have sv := rational_nonnegative p ab sw hw
  have ce := norm_mul p (unit_central ab) sv (ab yv) (ab balance) yu
  have dr := mul_chain p (ab kd) kv yv
  have sk := rational_nonnegative p ab sd hk
  obtain ⟨_,⟨_,rfl⟩,ek⟩ := rational_prefix p anc ab sd lo (Nat.zero_le b) hk
  have nv : ¬ Origin Q v := by
    intro ov
    obtain rfl := p.pin ov
    exact p.unit (p.incidence.rays.single (p.times_zero_right (product_axes balance).1)
      balance ▸ p.origin)
  have sr := square_product p (unit_central ab) sk sv kv
  have nr := p.product_nonzero (above_unit p ek) nv kv
  obtain ⟨_,tr,small'⟩ := small p anc ab lt sr nr (ab dr) ce
  have sz := square_product p (unit_central ab) sw sd wd
  have sh := square_product p (unit_central ab) (Growth.nonnegative p anc mk) sz mz
  have zr := rational_product p ab wd hk hw kv
  exact rational_strict_reflect p anc ab sh hb (rational_product p ab mz zr hm (ab tr)) small'

#print axioms rational_lower_reflect
#print axioms rational_strict_reflect
#print axioms rational_hot
#print axioms rational_cool
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Temperature
