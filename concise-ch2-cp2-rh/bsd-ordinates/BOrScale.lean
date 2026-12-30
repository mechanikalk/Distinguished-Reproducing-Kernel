import BRmReturn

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

/-- Squaring the index before the hit gives between one and
    four times the square of the start of its row. -/
theorem bor_window (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (dd : am_mul Q e o d d l)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o)
    (hn : rc_count Q e o n) (nc : ¬ SameRow Q c o)
    (div : CountDivision Q e o p n c a)
    (cc : am_mul Q e o c c s) (ps : am_mul Q e o p s r)
    (pr : am_mul Q e o p r t) (nn : am_mul Q e o n n u) (lt : am_mul Q e o l t y) :
    Within Q e o t u ∧ Within Q e o u y := by
  obtain ⟨hc,ha,⟨z,hz,_,az⟩,q,pc,qa⟩ := div
  have hq := count_mul w hp hc pc
  have pq := divisor_within w hp (aq_live w pc np nc) ⟨c,hc,pc⟩
  have aq := within_trans w ⟨z,hz,az⟩ pq
  obtain ⟨b,hb,dq⟩ := cd_mul w (rc_succ (count_one w) two) hq
  have nb := bds_harmonic_add w (bo_inside w) aq qa ((ri_double w two).mp dq)
  have qq := am_compose w pc (packet_commute w pc cc ps) pr
  exact ⟨be_both w hq hn ⟨a,ha,qa⟩ qq nn,
    be_both w hn hb nb nn (aq_quad w dd qq dq dq lt)⟩

/-- Transfer in either direction between the box at c enlarged
    by p and the original square box at n. -/
theorem bor_scale (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (dd : am_mul Q e o d d l)
    (hk : rc_count Q e o k) (lk : am_mul Q e o l k j)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o)
    (hn : rc_count Q e o n) (nc : ¬ SameRow Q c o)
    (div : CountDivision Q e o p n c a)
    (hv : Whole Q e o v) (pv : am_mul Q e o p v x)
    (kv : am_mul Q e o k v y) (kx : am_mul Q e o k x g) (jx : am_mul Q e o j x h)
    (cc : am_mul Q e o c c s) (ps : am_mul Q e o p s r) (nn : am_mul Q e o n n u) :
    (Box Q e o y r → Box Q e o g u) ∧ (Box Q e o h u → Box Q e o y r) := by
  have hd := rc_succ (count_one w) two
  have nd := ri_two_live w two
  have hl := count_mul w hd hd dd
  have hr := count_mul w hp (count_mul w div.1 div.1 cc) ps
  obtain ⟨t,ht,pr⟩ := cd_mul w hp hr
  obtain ⟨b,_,lt⟩ := cd_mul w hl ht
  have bounds := bor_window w two dd hp np hn nc div cc ps pr nn lt
  have py := packet_commute w kv pv kx
  have hy := whole_mul w (.inl hk) hv kv
  exact ⟨fun small => be_extent w bounds.1 (bq_box_mul w (be_self w hp) small py pr),
    fun small => be_drop w hp np hr hy py pr
      (be_drop w hl (aq_live w dd nd nd) ht (whole_mul w (.inl hp) hy py)
        (bhc_assoc w lk kx jx) lt (be_extent w bounds.2 small))⟩

#print axioms bor_window
#print axioms bor_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
