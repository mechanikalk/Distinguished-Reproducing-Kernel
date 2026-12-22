import RRSplitAlternative
import RRSplitWeak
import RHCutBound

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

variable {K L W : X → X → X → Prop} {g l k' j' h' : X}

/-- Two graphs of the same successor factors agree at every order
    precisely when the initial rows agree. -/
theorem rr_split_equal (w : rw_marked Q e o f M D P)
    (ru : Aligned Q e u) (rv : Aligned Q e v)
    (left : RRSplit Q e o u v h W) (right : RRSplit Q e o u v h' L) :
    (∀ k j t, rc_count Q e o k → rc_count Q e o j → (W k j t ↔ L k j t))
      ↔ SameRow Q h h' := by
  constructor
  · intro eq
    have wh := (left.1 o o h am_refl am_refl).mpr am_refl
    have lh := (eq o o h (rc_null am_refl) (rc_null am_refl)).mp wh
    exact (right.1 o o h am_refl am_refl).mp lh
  · intro hh k j t ck cj
    have lp := (rr_split_iff w ru rv).mp left k j t ck cj
    have rp := (rr_split_iff w ru rv).mp right k j t ck cj
    refine lp.trans (Iff.trans ?_ rp.symm)
    constructor
    · rintro ⟨a,b,g,uk,vj,ab,gh⟩
      exact ⟨a,b,g,uk,vj,ab,am_move w gh am_refl hh am_refl⟩
    · rintro ⟨a,b,g,uk,vj,ab,gh⟩
      exact ⟨a,b,g,uk,vj,ab,am_move w gh am_refl (am_rev hh) am_refl⟩

/-- Even the existing bound for the compact weights survives the shift. -/
theorem rr_shift_bound (w : rw_marked Q e o f M D P)
    (kval : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (cx : rc_count Q e o x) (px : ro_positive Q e o x) (read : K x x c)
    (term : CutWeight Q e o K k j c t ∨ RRShifted Q e o K c k j t) :
    ro_real_square Q e o t ∧ ∃ u h, am_mul Q e o x u e ∧ am_mul Q e o u u h ∧
      WindowLe Q e o t h := by
  rcases term with wt | ⟨i,_,wi⟩
  · exact cut_bound w kval cx px read wt
  · exact cut_bound w kval cx px read wi

/-- What the split tests alone determine. All comparisons are at the
    same compact entry. The two graphs are defined uniformly over it. -/
def RRSplitLaws (Q : X → X → Prop) (e o : X) (K : X → X → X → Prop) : Prop :=
  (∀ u v h, Aligned Q e u → IntrinsicSum Q u v e →
    RRSplit Q e o u v h (RRSplitPower Q e o u v h) ∧
    (∀ W, RRSplit Q e o u v h W ↔ ∀ k j t, rc_count Q e o k → rc_count Q e o j →
      (W k j t ↔ RRSplitPower Q e o u v h k j t)) ∧
    (∀ p W L, RRSplit Q e o u v h W → RRSplit Q e o u v p L →
      ((∀ k j t, rc_count Q e o k → rc_count Q e o j → (W k j t ↔ L k j t))
        ↔ SameRow Q h p)) ∧
    (∀ W, RRSplit Q e o u v h W →
      (∀ k j, rc_count Q e o k → rc_count Q e o j →
        ∃ t, W k j t ∧ ∀ s, W k j s → SameRow Q s t) ∧
      (∀ k j i m t x y, rc_count Q e o k → rc_count Q e o j →
        IntrinsicSum Q k e i → IntrinsicSum Q j e m →
        W k j t → W i j x → W k m y → IntrinsicSum Q x y t))) ∧
  (∀ x c u v h W, ro_positive Q e o x → K x x c → am_mul Q e o x u e →
    IntrinsicSum Q u v e → RRSplit Q e o u v h W →
    ((∀ k j t, rc_count Q e o k → rc_count Q e o j → (W k j t ↔ CutWeight Q e o K k j c t))
      ↔ am_mul Q e o u u h)) ∧
  (∀ x c, ro_positive Q e o x → K x x c →
    ∃ u v h p, am_mul Q e o x u e ∧ IntrinsicSum Q u v e ∧
      am_mul Q e o u u h ∧ am_mul Q e o u h p ∧
      RRSplit Q e o u v h (fun k j => CutWeight Q e o K k j c) ∧
      RRSplit Q e o u v p (RRShifted Q e o K c) ∧ (SameRow Q h p ↔ SameRow Q x e)) ∧
  (∀ x c k j t, rc_count Q e o x → ro_positive Q e o x → K x x c →
    (CutWeight Q e o K k j c t ∨ RRShifted Q e o K c k j t) →
    ro_real_square Q e o t ∧ ∃ u h, am_mul Q e o x u e ∧ am_mul Q e o u u h ∧
      WindowLe Q e o t h) ∧
  (∃ c, K e e c ∧ CutWeight Q e o K o o c e ∧ RRShifted Q e o K c o o e ∧
    ∀ k j t, rc_count Q e o k → rc_count Q e o j →
      (RRShifted Q e o K c k j t ↔ CutWeight Q e o K k j c t)) ∧
  (∃ x c h, rc_count Q e o x ∧ IntrinsicSum Q e e x ∧ ro_positive Q e o x ∧ K x x c ∧
      CutWeight Q e o K o o c h ∧ ¬ RRShifted Q e o K c o o h) ∧
  RRAxisLaws Q e o

theorem rr_split_laws (w : rw_marked Q e o f M D P)
    (kval : ∀ x y z, K x y z ↔ ac_compact Q e o x y z) :
    RRSplitLaws Q e o K := by
  refine ⟨?_,?_,?_,?_,?_,rr_shift_two w kval,rr_axis_laws w⟩
  · intro u v h ru uv
    have rv := az_diff_axis w ru am_unit uv
    refine ⟨rr_power_split w ru rv,fun _ => rr_split_iff w ru rv,
      fun _ _ _ s t => rr_split_equal w ru rv s t,?_⟩
    intro W split
    exact ⟨fun _ _ ck cj => rr_split_total w ru rv split ck cj,
      fun _ _ _ _ _ _ _ ck cj ik mj wt wx wy => rr_split_add w uv split ck cj ik mj wt wx wy⟩
  · intro x c u v h W px read xu uv split
    exact rr_split_exact w kval px read xu uv split
  · intro x c px read
    exact rr_shift_pair w kval px read
  · intro x c k j t cx px read term
    exact rr_shift_bound w kval cx px read term
  · obtain ⟨c,cc,_⟩ := (ac_total w e e).1
    have read := (kval _ _ _).mpr cc
    exact ⟨c,read,rr_shift_unit w kval read⟩

#print axioms rr_split_equal
#print axioms rr_shift_bound
#print axioms RRSplitLaws
#print axioms rr_split_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
