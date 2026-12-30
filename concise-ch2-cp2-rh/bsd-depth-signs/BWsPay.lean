import BWsPay1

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

/-- The two charges at index d and the previous charge at j have
    one clearing. For any k ≤ p the previous charge pays for the
    full increase after multiplication by k. -/
theorem bws_pay (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (hl : rc_count Q e o l)
    (hp : rc_count Q e o p) (pj : am_mul Q e o p j d)
    (hk : rc_count Q e o k) (kp : Within Q e o k p)
    (xz : IntrinsicSum Q x z y) (hx : Whole Q e o x) (hy : Whole Q e o y) (hz : Whole Q e o z)
    (hu : rc_count Q e o u) (hv : rc_count Q e o v) (ha : rc_count Q e o a)
    (left : (rc_count Q e o x ∧ SameRow Q u o) ∨
      ∃ i t, am_mul Q e o l x i ∧ am_mul Q e o d u t ∧ IntrinsicSum Q i t o)
    (right : (rc_count Q e o y ∧ SameRow Q v o) ∨
      ∃ i t, am_mul Q e o l y i ∧ am_mul Q e o d v t ∧ IntrinsicSum Q i t o)
    (prev : (rc_count Q e o z ∧ SameRow Q a o) ∨
      ∃ i t, am_mul Q e o l z i ∧ am_mul Q e o j a t ∧ IntrinsicSum Q i t o)
    (ku : am_mul Q e o k u b) (kv : am_mul Q e o k v c)
    (br : IntrinsicSum Q b a r) : Within Q e o c r := by
  have np : ¬ SameRow Q p o := fun po => nd ((am_zero w pj).mpr (.inl po))
  have hb := count_mul w hk hu ku
  have hc := count_mul w hk hv kv
  have hr := count_add w hb ha br
  obtain ⟨i,hi,pu⟩ := cd_mul w hp hu
  obtain ⟨t,_,pv⟩ := cd_mul w hp hv
  obtain ⟨s,ia⟩ := (an_group w).reversible.toProbeSum.total i a
  have ts := bws_pay_prime w hd nd hl hp pj xz hx hy hz hu hv ha left right prev pu pv ia
  obtain ⟨m,_,pb⟩ := cd_mul w hp hb
  obtain ⟨n,_,pc⟩ := cd_mul w hp hc
  obtain ⟨q,_,pr⟩ := cd_mul w hp hr
  obtain ⟨x',_,ka⟩ := cd_mul w hk ha
  obtain ⟨y',_,pa⟩ := cd_mul w hp ha
  obtain ⟨z',_,ks⟩ := cd_mul w hk (count_add w hi ha ia)
  have xy := be_mono w ha kp (aq_comm w ka (cd_axis w ha)) (aq_comm w pa (cd_axis w ha))
  have nz := be_mono w hk ts (packet_commute w pv kv pc) ks
  have mx := ag_distrib w ia (packet_commute w pu ku pb) ka ks
  exact be_order w hp np hc hr pc pr (within_trans w nz
    (bds_harmonic_add w (bo_inside w) xy mx (ag_distrib w br pb pa pr)))

#print axioms bws_pay
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
