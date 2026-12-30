import BGbTriangle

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
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- Bound the residual of the prime-power part by a single triangle,
    uniformly over all representatives of the scans. -/
theorem bgb_inner (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (hv : rc_count Q e o v) (hu : rc_count Q e o u)
    (rate : BGeRate Q e o v u F) :
    ∃ b, rc_count Q e o b ∧ ∀ n x t a z, rc_count Q e o n → ¬ SameRow Q n o →
      Within Q e o b n → BOTotal Q e o F n x → BOTotal Q e o (BAOnes Q e) n t →
      am_mul Q e o u x a → am_mul Q e o v t z →
        ∃ y, IntrinsicSum Q y z a ∧ Box Q e o y t := by
  obtain ⟨R,src,thin,measure⟩ := bge_measure w data hv hu rate
  obtain ⟨d,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have hd := rc_succ (count_one w) two
  have nd := ri_two_live w two
  obtain ⟨b,hb,small⟩ := thin d hd nd
  refine ⟨b,hb,?_⟩
  intro n x t a z hn nn bn tx tri ux vt
  obtain ⟨y,ty⟩ := bo_exists w (bo_sum_data w src) (rc_null am_refl) hn
  obtain ⟨q,_,sq⟩ := cd_mul w hn hn
  obtain ⟨l,dt,_⟩ := am_total w (cd_axis w hd) t
  obtain ⟨s,dy,_⟩ := am_total w (cd_axis w hd) y
  obtain ⟨ht,_,_,ql⟩ := bgb_triangle w hn nn sq tri ((ri_double w two).mp dt)
  exact ⟨y,measure n x t y a z tx tri ty ux vt,
    be_drop w hd nd ht (bo_signed w (bo_sum_data w src) ty) dy dt
      (be_extent w ql (small n y s q hn nn bn ty dy sq))⟩

/-- If v ≤ k u and u is positive, then |u x − v t| ≤ t
    implies |x| ≤ (k+1)t. -/
theorem bgb_size_inner (w : rw_marked Q e o f M D P)
    (hv : rc_count Q e o v) (hu : rc_count Q e o u) (nu : ¬ SameRow Q u o)
    (ht : rc_count Q e o t) (hx : Whole Q e o x)
    (hk : rc_count Q e o k) (ke : IntrinsicSum Q k e j)
    (ku : am_mul Q e o k u l) (vl : Within Q e o v l)
    (ux : am_mul Q e o u x a) (vt : am_mul Q e o v t z)
    (yz : IntrinsicSum Q y z a) (bound : Box Q e o y t)
    (jt : am_mul Q e o j t s) : Box Q e o x s := by
  have hj := rc_succ hk ke
  have hs := count_mul w hj ht jt
  obtain ⟨r,_,ju⟩ := cd_mul w hj hu
  obtain ⟨b,_,us⟩ := cd_mul w hu hs
  obtain ⟨c,ve⟩ := (an_group w).reversible.toProbeSum.total v e
  have lu := ad_right w (an_group w) ke ku am_one_left ju
  have cr := bds_harmonic_add w vl (be_pos w hu nu) ve lu
  obtain ⟨d,_,ct⟩ := cd_mul w (rc_succ hv ve) ht
  have rt := am_compose w (aq_comm w ju (cd_axis w hu)) jt us
  have db := be_mono w ht cr (aq_comm w ct (cd_axis w ht)) (aq_comm w rt (cd_axis w ht))
  have zt := ad_right w (an_group w) ve vt am_one_left ct
  exact be_drop w hu nu hs hx ux us (be_extent w db
    (be_plus w (be_self w (count_mul w hv ht vt)) bound (an_swap w yz) zt))

#print axioms bgb_inner
#print axioms bgb_size_inner
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
