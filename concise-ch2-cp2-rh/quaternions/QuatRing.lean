import QuatProduct

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q u v : X}

/-- Addition of the two coefficients, using the same sum as on the plane. -/
def QuatSum (Q : X → X → Prop) (a b c d u v : X) : Prop :=
  IntrinsicSum Q a c u ∧ IntrinsicSum Q b d v

theorem quat_sum_assoc (w : rw_marked Q e o f M D P)
    (ac : QuatSum Q a b c d i j) (cg : QuatSum Q c d g h k l) :
    QuatSum Q i j g h u v ↔ QuatSum Q a b k l u v := by
  have law := an_group w
  have step {A B C I K U : X} (ab : IntrinsicSum Q A B I) (bc : IntrinsicSum Q B C K) :
      IntrinsicSum Q I C U ↔ IntrinsicSum Q A K U := by
    constructor
    · intro left
      obtain ⟨_,right⟩ := law.reversible.toProbeSum.total A K
      exact (ag_rows w am_refl am_refl (law.assoc ab bc left right)).mpr right
    intro right
    obtain ⟨_,left⟩ := law.reversible.toProbeSum.total I C
    exact (ag_rows w am_refl am_refl (law.assoc ab bc left right)).mp left
  exact ⟨fun t => ⟨(step ac.1 cg.1).mp t.1,(step ac.2 cg.2).mp t.2⟩,
    fun t => ⟨(step ac.1 cg.1).mpr t.1,(step ac.2 cg.2).mpr t.2⟩⟩

theorem quat_sum_neg (w : rw_marked Q e o f M D P)
    (ra : Aligned Q e a) (rb : Aligned Q e b) :
    ∃ c d, Aligned Q e c ∧ Aligned Q e d ∧ QuatSum Q a b c d o o ∧ QuatSum Q c d a b o o := by
  obtain ⟨c,ac,ca⟩ := (an_group w).inverse a
  obtain ⟨d,bd,db⟩ := (an_group w).inverse b
  exact ⟨c,d,az_diff_axis w ra (am_null w) ac,az_diff_axis w rb (am_null w) bd,
    ⟨ac,bd⟩,ca,db⟩

/-- Changing names of either input preserves every output representative. -/
theorem quat_ring_rows (w : rw_marked Q e o f M D P)
    (t : QuatMul Q e o a b c d u v) (ag : SameRow Q a g) (bh : SameRow Q b h)
    (ci : SameRow Q c i) (dj : SameRow Q d j) : QuatMul Q e o g h i j u v := by
  obtain ⟨ra,rb,rc,rd,_⟩ := quat_mul_axes w t
  obtain ⟨x,fx⟩ := quat_act_total w rc rd f
  obtain ⟨y,xy⟩ := quat_act_total w ra rb x
  exact quat_product_forced w (quat_act_move w fx ci dj am_refl am_refl)
    (quat_act_move w xy ag bh am_refl am_refl) (quat_compose w t fx xy)

/-- Both orders of composition evaluate the same three actions at f.
    The final coefficient rows can be represented by the same u and v. -/
theorem quat_mul_assoc (w : rw_marked Q e o f M D P)
    (ac : QuatMul Q e o a b c d i j) (cg : QuatMul Q e o c d g h k l) :
    QuatMul Q e o i j g h u v ↔ QuatMul Q e o a b k l u v := by
  obtain ⟨ra,rb,rc,rd,_⟩ := quat_mul_axes w ac
  obtain ⟨_,_,rg,rh,_⟩ := quat_mul_axes w cg
  obtain ⟨x,fx⟩ := quat_act_total w rg rh f
  obtain ⟨y,xy⟩ := quat_act_total w rc rd x
  obtain ⟨z,yz⟩ := quat_act_total w ra rb y
  have xz := quat_compose w ac xy yz
  have fy := quat_compose w cg fx xy
  exact ⟨fun left => quat_product_forced w fy yz (quat_compose w left fx xz),
    fun right => quat_product_forced w fx xz (quat_compose w right fy yz)⟩

theorem quat_mul_unit (w : rw_marked Q e o f M D P)
    (ra : Aligned Q e a) (rb : Aligned Q e b) :
    QuatMul Q e o e o a b a b ∧ QuatMul Q e o a b e o a b := by
  obtain ⟨x,fx⟩ := quat_act_total w ra rb f
  exact ⟨quat_product_forced w fx (quat_scalar w am_one_left) fx,
    quat_product_forced w (quat_scalar w am_one_left) fx fx⟩

/-- Apply one operator to the sum of the two inner outputs. -/
theorem quat_left_distrib (w : rw_marked Q e o f M D P)
    (ac : QuatMul Q e o a b c d i j) (ag : QuatMul Q e o a b g h k l)
    (cg : QuatSum Q c d g h p q) (ik : QuatSum Q i j k l u v) :
    QuatMul Q e o a b p q u v := by
  obtain ⟨ra,rb,rc,rd,_⟩ := quat_mul_axes w ac
  obtain ⟨_,_,rg,rh,_⟩ := quat_mul_axes w ag
  obtain ⟨x,fx⟩ := quat_act_total w rc rd f
  obtain ⟨y,fy⟩ := quat_act_total w rg rh f
  obtain ⟨z,xy⟩ := (an_group w).reversible.toProbeSum.total x y
  obtain ⟨s,xs⟩ := quat_act_total w ra rb x
  obtain ⟨t,yt⟩ := quat_act_total w ra rb y
  obtain ⟨r,st⟩ := (an_group w).reversible.toProbeSum.total s t
  exact quat_product_forced w (quat_add w fx fy cg.1 cg.2 xy) (quat_act_add w xs yt xy st)
    (quat_add w (quat_compose w ac fx xs) (quat_compose w ag fy yt) ik.1 ik.2 st)

/-- Evaluate both outer operators on the same inner output. -/
theorem quat_right_distrib (w : rw_marked Q e o f M D P)
    (ag : QuatMul Q e o a b g h i j) (cg : QuatMul Q e o c d g h k l)
    (ac : QuatSum Q a b c d p q) (ik : QuatSum Q i j k l u v) :
    QuatMul Q e o p q g h u v := by
  obtain ⟨ra,rb,rg,rh,_⟩ := quat_mul_axes w ag
  obtain ⟨rc,rd,_⟩ := quat_mul_axes w cg
  obtain ⟨x,fx⟩ := quat_act_total w rg rh f
  obtain ⟨s,xs⟩ := quat_act_total w ra rb x
  obtain ⟨t,xt⟩ := quat_act_total w rc rd x
  obtain ⟨r,st⟩ := (an_group w).reversible.toProbeSum.total s t
  exact quat_product_forced w fx (quat_add w xs xt ac.1 ac.2 st)
    (quat_add w (quat_compose w ag fx xs) (quat_compose w cg fx xt) ik.1 ik.2 st)

/-- The additive inverse of the unit negates both coefficients on either side. -/
theorem quat_minus_unit (w : rw_marked Q e o f M D P) (en : IntrinsicSum Q e n o)
    (ra : Aligned Q e a) (rb : Aligned Q e b) (neg : QuatSum Q a b c d o o) :
    QuatMul Q e o n o a b c d ∧ QuatMul Q e o a b n o c d := by
  obtain ⟨i,_,ai,_⟩ := am_star_total w ra
  obtain ⟨j,_,bj,_⟩ := am_star_total w rb
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  exact ⟨⟨i,j,c,o,d,o,ai,bj,(an_left w en).mpr neg.1,am_zero_left,
      (an_left w en).mpr neg.2,am_zero_left,(zero c).2,(zero d).2⟩,
    ⟨n,o,c,o,o,d,an_self w en,am_star_zero,(an_right w en ra).mpr neg.1,
      am_zero_right w rb,am_zero_right w ra,(an_right w en rb).mpr neg.2,
      (zero c).2,(zero d).1⟩⟩

theorem quat_mul_neg (w : rw_marked Q e o f M D P)
    (t : QuatMul Q e o a b c d u v) (ag : QuatSum Q a b g h o o)
    (ci : QuatSum Q c d i j o o) (uk : QuatSum Q u v k l o o) :
    QuatMul Q e o g h c d k l ∧ QuatMul Q e o a b i j k l := by
  obtain ⟨ra,rb,rc,rd,ru,rv⟩ := quat_mul_axes w t
  obtain ⟨n,en,_⟩ := (an_group w).inverse e
  obtain ⟨left,right⟩ := quat_minus_unit w en ru rv uk
  exact ⟨(quat_mul_assoc w (quat_minus_unit w en ra rb ag).1 t).mpr left,
    (quat_mul_assoc w t (quat_minus_unit w en rc rd ci).2).mp right⟩

def QuatRingLaws (Q : X → X → Prop) (e o : X) : Prop :=
  (∀ a b, QuatSum Q o o a b a b ∧ QuatSum Q a b o o a b) ∧
  (∀ a b c d u v, QuatSum Q a b c d u v → QuatSum Q c d a b u v) ∧
  (∀ a b c d g h i j k l u v, QuatSum Q a b c d i j → QuatSum Q c d g h k l →
    (QuatSum Q i j g h u v ↔ QuatSum Q a b k l u v)) ∧
  (∀ a b, Aligned Q e a → Aligned Q e b →
    ∃ c d, Aligned Q e c ∧ Aligned Q e d ∧ QuatSum Q a b c d o o ∧ QuatSum Q c d a b o o) ∧
  (∀ a b c d g h i j u v, QuatMul Q e o a b c d u v →
    SameRow Q a g → SameRow Q b h → SameRow Q c i → SameRow Q d j → QuatMul Q e o g h i j u v) ∧
  (∀ a b c d g h i j k l u v, QuatMul Q e o a b c d i j → QuatMul Q e o c d g h k l →
    (QuatMul Q e o i j g h u v ↔ QuatMul Q e o a b k l u v)) ∧
  (∀ a b, Aligned Q e a → Aligned Q e b →
    QuatMul Q e o e o a b a b ∧ QuatMul Q e o a b e o a b) ∧
  (∀ a b c d g h i j k l p q u v, QuatMul Q e o a b c d i j → QuatMul Q e o a b g h k l →
    QuatSum Q c d g h p q → QuatSum Q i j k l u v → QuatMul Q e o a b p q u v) ∧
  (∀ a b c d g h i j k l p q u v, QuatMul Q e o a b g h i j → QuatMul Q e o c d g h k l →
    QuatSum Q a b c d p q → QuatSum Q i j k l u v → QuatMul Q e o p q g h u v) ∧
  (∀ n a b c d, IntrinsicSum Q e n o → Aligned Q e a → Aligned Q e b → QuatSum Q a b c d o o →
    QuatMul Q e o n o a b c d ∧ QuatMul Q e o a b n o c d) ∧
  (∀ a b c d g h i j k l u v, QuatMul Q e o a b c d u v → QuatSum Q a b g h o o →
    QuatSum Q c d i j o o → QuatSum Q u v k l o o →
    QuatMul Q e o g h c d k l ∧ QuatMul Q e o a b i j k l)

theorem quat_ring_laws (w : rw_marked Q e o f M D P) : QuatRingLaws Q e o := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  exact ⟨fun a b => ⟨⟨(zero a).1,(zero b).1⟩,(zero a).2,(zero b).2⟩,
    fun _ _ _ _ _ _ t => ⟨an_swap w t.1,an_swap w t.2⟩,
    fun _ _ _ _ _ _ _ _ _ _ _ _ => quat_sum_assoc w,
    fun _ _ => quat_sum_neg w,
    fun _ _ _ _ _ _ _ _ _ _ => quat_ring_rows w,
    fun _ _ _ _ _ _ _ _ _ _ _ _ => quat_mul_assoc w,
    fun _ _ => quat_mul_unit w,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => quat_left_distrib w,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => quat_right_distrib w,
    fun _ _ _ _ _ => quat_minus_unit w,
    fun _ _ _ _ _ _ _ _ _ _ _ _ => quat_mul_neg w⟩

#print axioms QuatSum
#print axioms quat_sum_assoc
#print axioms quat_sum_neg
#print axioms quat_ring_rows
#print axioms quat_mul_assoc
#print axioms quat_mul_unit
#print axioms quat_left_distrib
#print axioms quat_right_distrib
#print axioms quat_minus_unit
#print axioms quat_mul_neg
#print axioms QuatRingLaws
#print axioms quat_ring_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
