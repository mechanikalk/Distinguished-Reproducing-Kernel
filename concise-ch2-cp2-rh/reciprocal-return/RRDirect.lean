import RRContact
import RREither
import RRSecond
import RRWeights
import RRRecurrence

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}

/-- The positive input has an actual successor, two reciprocal rows,
    a complement, a predecessor and a unique initial output. -/
theorem rr_at_input (w : rw_marked Q e o f M D P)
    (pn : ro_positive Q e o n) :
    ∃ m u v b p h, IntrinsicSum Q n e m ∧ am_mul Q e o n u e ∧
      am_mul Q e o m v e ∧ IntrinsicSum Q u b e ∧ IntrinsicSum Q p e n ∧
      RRInitial Q e o n h ∧ (∀ c, RRInitial Q e o n c → SameRow Q c h) ∧
      RRSplit Q e o u b h (RRWeight Q e o n) ∧
      ∀ k j, rc_count Q e o k → rc_count Q e o j →
        ∃ t, RRWeight Q e o n k j t ∧ ∀ s, RRWeight Q e o n k j s → SameRow Q s t := by
  have rn := am_star_axis w (ro_self w pn.1)
  obtain ⟨m,rm,nm,_⟩ := ah_sum w rn am_unit
  obtain ⟨u,ru,_,_,nu,_⟩ := am_inverse w rn pn.2
  obtain ⟨v,_,_,_,mv,_⟩ := am_inverse w rm (ro_rise w pn.1 (ro_unit w) nm).2
  obtain ⟨b,ub⟩ := (an_group w).reversible.onto u e
  obtain ⟨p,ep⟩ := (an_group w).reversible.onto e n
  obtain ⟨h,uu,unique⟩ := am_total w ru u
  have init := (rr_initial w pn nu).mpr uu
  have graph := rr_native_split w pn nu ub init
  exact ⟨m,u,v,b,p,h,nm,nu,mv,ub,an_swap w ep,init,
    fun c alt => unique c ((rr_initial w pn nu).mp alt),graph,
    fun _ _ => rr_split_total w ru (az_diff_axis w ru am_unit ub) graph⟩

/-- One arithmetic conclusion for every positive scalar and all
    internal moment counts. No existing table weights occur here. -/
def RRArithmetic (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  (∀ h, RRInitial Q e o e h ↔ SameRow Q h e) ∧
  RRRecurrence Q e o e (RRInitial Q e o) ∧ RRRecurrenceLaws Q e o ∧
  ∀ n, ro_positive Q e o n →
    (∃ m u v b p h, IntrinsicSum Q n e m ∧ am_mul Q e o n u e ∧
      am_mul Q e o m v e ∧ IntrinsicSum Q u b e ∧ IntrinsicSum Q p e n ∧
      RRInitial Q e o n h ∧ (∀ c, RRInitial Q e o n c → SameRow Q c h) ∧
      RRSplit Q e o u b h (RRWeight Q e o n) ∧
      ∀ k j, rc_count Q e o k → rc_count Q e o j →
        ∃ t, RRWeight Q e o n k j t ∧ ∀ s, RRWeight Q e o n k j s → SameRow Q s t) ∧
    ∀ m u v, IntrinsicSum Q n e m → am_mul Q e o n u e → am_mul Q e o m v e →
      RRStep Q e o K L n m u v ∧
      (∀ h, RRInitial Q e o n h ↔ RRThrough Q e o K L u v h) ∧
      ∀ b, IntrinsicSum Q u b e →
        (∀ p, RRMultiplier Q e o u b p ↔ IntrinsicSum Q p e n) ∧
        (∀ h W, RRSplit Q e o u b h W →
          (RRThrough Q e o K L u v h ↔ ∀ k j t, rc_count Q e o k → rc_count Q e o j →
            (W k j t ↔ RRWeight Q e o n k j t))) ∧
        (∀ h, RRInitial Q e o n h →
          RRSplit Q e o u b h (RRWeight Q e o n) ∧
          ∀ k j t, RRWeight Q e o n k j t ↔ RRSplitPower Q e o u b h k j t) ∧
        ∀ p k j i l t x y, IntrinsicSum Q p e n →
          rc_count Q e o k → rc_count Q e o j → IntrinsicSum Q k e i → IntrinsicSum Q j e l →
          RRWeight Q e o n k j t → RRWeight Q e o n i j x → RRWeight Q e o n k l y →
          IntrinsicSum Q x y t ∧ am_mul Q e o p x y

theorem rr_arithmetic (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    RRArithmetic Q e o K L := by
  refine ⟨fun _ => rr_initial_one w,(rr_recurrence_unit w).mpr
    (fun _ _ _ _ pn nu => rr_initial w pn nu),rr_recurrence_laws w,?_⟩
  intro n pn
  refine ⟨rr_at_input w pn,?_⟩
  intro m u v nm nu mv
  have su := ro_self w (cut_inverse w pn nu).1
  have pv := cut_inverse w (ro_rise w pn.1 (ro_unit w) nm) mv
  refine ⟨rr_step w kc lc pn nm nu mv,fun _ => (rr_initial w pn nu).trans
    (rr_through_iff w kc lc su (am_star_axis w (ro_self w pv.1)) pv.2).symm,?_⟩
  intro b ub
  refine ⟨fun _ => rr_predecessor w pn nu ub,
    fun _ _ => rr_exact w kc lc pn nm nu mv ub,
    fun _ init => ⟨rr_native_split w pn nu ub init,fun _ _ _ => rr_power_graph w pn nu ub init⟩,?_⟩
  obtain ⟨h,uu,_⟩ := am_total w (am_star_axis w su) u
  have split := rr_native_split w pn nu ub ((rr_initial w pn nu).mpr uu)
  exact fun _ _ _ _ _ _ _ _ prev => rr_children w pn nu ub prev split

/-- An exact criterion on the original two-return vocabulary for the
    initial row of any candidate graph with the same two successors. -/
def RRCharacterization (Q : X → X → Prop) (e o : X) : Prop :=
  (∀ n u b h W, ro_positive Q e o n → am_mul Q e o n u e → IntrinsicSum Q u b e →
      RRSplit Q e o u b h W → (RRRaw Q e n h ↔ ∀ k j t, rc_count Q e o k → rc_count Q e o j →
        (W k j t ↔ RRWeight Q e o n k j t)))

theorem rr_characterization (w : rw_marked Q e o f M D P) (view : RRViewLaw Q e o) :
    RRCharacterization Q e o := by
  intro n u b h W pn nu ub split
  have ru := am_star_axis w (ro_self w (cut_inverse w pn nu).1)
  obtain ⟨d,uu,unique⟩ := am_total w ru u
  have native := rr_native_split w pn nu ub ((rr_initial w pn nu).mpr uu)
  have same : am_mul Q e o u u h ↔ SameRow Q h d :=
    ⟨unique h,fun hd => am_move w uu am_refl am_refl (am_rev hd)⟩
  have raw := (view.2 n pn).2.2.2.2.1 h
  exact ((raw.trans (rr_initial w pn nu)).trans same).trans
    (rr_split_equal w ru (az_diff_axis w ru am_unit ub) split native).symm

/-- A separate datum entry for the arithmetic derivation, before
    comparisons to the older graph or any alternative readings. -/
theorem rr_direct (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ K L, rax_solution Q e K L ∧
      ∃ o, Origin Q o ∧ (RRViewLaw Q e o ∧ RRContactLaw Q e o ∧ RRSigns Q e o ∧
        RRSelection Q e o ∧ RREither Q e o ∧ RRSecond Q e o ∧
        RRCharacterization Q e o ∧ RRArithmetic Q e o K L) ∧
        hs_member K L (RRViewLaw Q e o ∧ RRContactLaw Q e o ∧ RRSigns Q e o ∧
        RRSelection Q e o ∧ RREither Q e o ∧ RRSecond Q e o ∧
        RRCharacterization Q e o ∧ RRArithmetic Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have view := rr_view_law w sol ee
  have laws := And.intro view (And.intro (rr_contact_law w sol ee) (And.intro (rr_signs w sol ee)
    (And.intro (rr_selection w sol ee) (And.intro (rr_either w sol ee) (And.intro (rr_second w sol ee)
      (And.intro (rr_characterization w view) (rr_arithmetic w kc lc)))))))
  exact ⟨_,_,sol,o,ra_origin w,laws,(hs_member_rule sol _).mp laws⟩

#print axioms rr_at_input
#print axioms RRArithmetic
#print axioms rr_arithmetic
#print axioms RRCharacterization
#print axioms rr_characterization
#print axioms rr_direct

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
