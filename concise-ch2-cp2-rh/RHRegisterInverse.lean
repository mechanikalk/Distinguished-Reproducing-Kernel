import RHShearClosure
import RHKernelBound
import RHChartExample

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B R S N T : X → X → Prop}
variable {U V : X → X → X → Prop}


/-- At a ball cell the pole alternative is impossible. The inverse
    equation alone characterizes all names of the second output. -/
theorem register_partner (w : rw_marked Q e o f M D P)
    (k : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (bx : rball Q e o x) (by' : rball Q e o y)
    (xn : IntrinsicSum Q x n o) (kc : K n y c) :
    L x y a ↔ am_mul Q e o c a e := by
  have first := (k _ _ _).mp kc
  apply (l _ _ _).trans
  refine ⟨?_,fun m => (hs_opposite_cells w xn).mpr ⟨c,first,.inr m⟩⟩
  intro h
  obtain ⟨t,kt,inv⟩ := (hs_opposite_cells w xn).mp h
  rcases inv with ⟨_,ao⟩|ta
  · obtain ⟨_,_,_,_,ma⟩ := partner_factor w bx by' h
    exact (am_one_live w ((am_zero w ma).mpr (.inr ao))).elim
  exact am_move w ta (ac_compact_unique w kt first) am_refl am_refl

theorem register_compact (w : rw_marked Q e o f M D P)
    (k : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (bx : rball Q e o x) (by' : rball Q e o y)
    (xn : IntrinsicSum Q x n o) (la : L x y a) :
    K n y c ↔ am_mul Q e o c a e := by
  refine ⟨fun kc => (register_partner w k l bx by' xn kc).mp la,?_⟩
  intro ca
  exact (k _ _ _).mpr ((hs_opposite_back w (an_swap w xn)).mpr
    ⟨a,(l _ _ _).mp la,.inr (am_reverse w ca)⟩)

/-- Reflect the first argument. On the common ball the two
    coefficients multiply to the unit in both orders. Their actions
    undo each other on every point, including the blank. -/
theorem register_inverse (w : rw_marked Q e o f M D P)
    (k : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (bx : rball Q e o x) (by' : rball Q e o y)
    (xn : IntrinsicSum Q x n o) (kc : K n y c) (la : L x y a) :
    am_mul Q e o c a e ∧ am_mul Q e o a c e ∧
    (∀ p z, am_mul Q e o c p z ↔ am_mul Q e o a z p) ∧
    ∀ p z, CellAction Q (CalFirst (Contact.Agree Q)) n y p z ↔
      CellAction Q (CalSecond (Contact.Agree Q)) x y z p := by
  have ca := (register_partner w k l bx by' xn kc).mp la
  have s := rax_solution_iff.mpr (au_criterion.mpr ⟨o,f,M,D,P,w,k,l⟩)
  have cell := act_cell s (ra_origin w)
  refine ⟨ca,am_reverse w ca,act_reciprocal w ca,?_⟩
  intro p z
  have first := (cell n y p z).1.trans (act_apply w (compact_entries w k).2.1 kc)
  have second := (cell x y z p).2.trans (act_apply w (partner_entries w l).2.1 la)
  exact first.trans ((act_reciprocal w ca p z).trans second.symm)

/-- The joint statement includes existence of the region and of
    all the reflected coefficients that occur in the inverse law. -/
theorem register_ball (w : rw_marked Q e o f M D P)
    (k : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    (rball Q e o o ∧ ∃ x, rball Q e o x ∧ ¬ SameRow Q x o) ∧
    ∀ x y, rball Q e o x → rball Q e o y →
      (∃ n c a, IntrinsicSum Q x n o ∧ K n y c ∧ L x y a) ∧
      (∀ n c a, IntrinsicSum Q x n o → K n y c → (L x y a ↔ am_mul Q e o c a e)) ∧
      (∀ n c a, IntrinsicSum Q x n o → L x y a → (K n y c ↔ am_mul Q e o c a e)) ∧
      ∀ n c a, IntrinsicSum Q x n o → K n y c → L x y a →
        am_mul Q e o c a e ∧ am_mul Q e o a c e ∧
        (∀ p z, am_mul Q e o c p z ↔ am_mul Q e o a z p) ∧
        ∀ p z, CellAction Q (CalFirst (Contact.Agree Q)) n y p z ↔
          CellAction Q (CalSecond (Contact.Agree Q)) x y z p := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have oo : hs_pair Q e o false e o e o e :=
    (hs_affine w).mpr ⟨o,o,ap_zero w o,(zero o).1,(zero e).2⟩
  have bo := (hs_ball w oo).mpr (ro_unit w)
  obtain ⟨a,ba,ne,_⟩ := chart_example w k l
  refine ⟨⟨bo,a,ba,ne⟩,?_⟩
  intro x y bx by'
  obtain ⟨n,xn,_⟩ := (an_group w).inverse x
  obtain ⟨⟨c,h,_⟩,_⟩ := ac_total w n y
  obtain ⟨_,a,g,_⟩ := ac_total w x y
  exact ⟨⟨n,c,a,xn,(k n y c).mpr h,(l x y a).mpr g⟩,
    fun _ _ _ => register_partner w k l bx by',
    fun _ _ _ => register_compact w k l bx by',
    fun _ _ _ => register_inverse w k l bx by'⟩

/-- The recovered action has this inverse at every admissible
    unit for every pair accepted by the observation test. -/
theorem register_reflection (h : Concise.ContactInput.datum Q) :
    (∃ e, ContactLevel Q e e) ∧
    ∀ e, ContactLevel Q e e →
      (∃ K L, Concise.ContactInput.observe Q e K L) ∧
      ∀ K L, Concise.ContactInput.observe Q e K L →
        ∃ o, Origin Q o ∧ hs_member K L (
    (rball Q e o o ∧ ∃ x, rball Q e o x ∧ ¬ SameRow Q x o) ∧
    ∀ x y, rball Q e o x → rball Q e o y →
      (∃ n c a, IntrinsicSum Q x n o ∧ K n y c ∧ L x y a) ∧
      (∀ n c a, IntrinsicSum Q x n o → K n y c → (L x y a ↔ am_mul Q e o c a e)) ∧
      (∀ n c a, IntrinsicSum Q x n o → L x y a → (K n y c ↔ am_mul Q e o c a e)) ∧
      ∀ n c a, IntrinsicSum Q x n o → K n y c → L x y a →
        am_mul Q e o c a e ∧ am_mul Q e o a c e ∧
        (∀ p z, am_mul Q e o c p z ↔ am_mul Q e o a z p) ∧
        ∀ p z, CellAction Q (CalFirst (Contact.Agree Q)) n y p z ↔
          CellAction Q (CalSecond (Contact.Agree Q)) x y z p) := by
  obtain ⟨unit,read⟩ := shear_equation h
  obtain ⟨_,_,units,tables,_⟩ := shear_selection h
  refine ⟨unit,?_⟩
  intro e loop
  obtain ⟨U,V,s⟩ := (units e).mpr loop
  have eq := (read e loop).1
  refine ⟨⟨U,V,(eq U V).mpr ((tables e U V).mp s).2⟩,?_⟩
  intro K L obs
  have sol := (tables e K L).mpr ⟨loop,(eq K L).mp obs⟩
  obtain ⟨o,_,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  exact ⟨o,ra_origin w,(hs_member_rule sol _).mp (register_ball w k l)⟩

#print axioms register_partner
#print axioms register_compact
#print axioms register_inverse
#print axioms register_ball
#print axioms register_reflection
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
