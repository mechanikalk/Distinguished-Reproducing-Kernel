import RRProbeStep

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

variable {h : X} {K W : X → X → X → Prop}

/-- At the blank parent every complementary scalar pair gives exactly
    the same blank children. -/
theorem rr_probe_blank_step (w : rw_marked Q e o f M D P)
    (ru : Aligned Q e u) (uv : IntrinsicSum Q u v e) (tz : SameRow Q t o) :
    (RRShared Q e o u v x y ∧ IntrinsicSum Q x y t) ↔
      (SameRow Q x o ∧ SameRow Q y o) := by
  apply Iff.trans (rr_probe_conserve w ru uv)
  constructor
  · rintro ⟨_,ux,vy⟩
    exact ⟨(am_zero w ux).mpr (.inr tz),(am_zero w vy).mpr (.inr tz)⟩
  rintro ⟨xz,yz⟩
  have et : IntrinsicSum Q e t e := (rc_add_zero w tz).mpr am_refl
  have rv := az_diff_axis w ru am_unit uv
  exact ⟨az_diff_axis w am_unit am_unit et,
    am_move w (am_zero_right w ru) am_refl (am_rev tz) (am_rev xz),
    am_move w (am_zero_right w rv) am_refl (am_rev tz) (am_rev yz)⟩

/-- At the counted compact weights, the parent t itself is an actual
    common column, because its adjoint is t. The criterion holds for
    every two proposed output names. -/
theorem rr_probe_cut (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (cn : rc_count Q e o n) (pn : ro_positive Q e o n) (rd : K n n c)
    (nu : am_mul Q e o n u e) (uv : IntrinsicSum Q u v e)
    (ck : rc_count Q e o k) (cj : rc_count Q e o j) (wt : CutWeight Q e o K k j c t)
    (ki : IntrinsicSum Q k e i) (jm : IntrinsicSum Q j e m) :
    (CutWeight Q e o K i j c x ∧ CutWeight Q e o K k m c y) ↔
      (ap_value Q e o u t x ∧ ap_value Q e o v t y ∧ IntrinsicSum Q x y t) := by
  have tt := ro_self w (cut_bound w kc cn pn rd wt).1
  have ru := am_star_axis w (ro_self w (cut_inverse w pn nu).1)
  obtain ⟨h,uu,_⟩ := am_total w ru u
  have S := rr_split_read w kc pn rd nu uv uu
  obtain ⟨L,R⟩ := S.2 k j t ck cj wt
  constructor
  · rintro ⟨wx,wy⟩
    have ux := (L i x ki).mp wx
    have vy := (R m y jm).mp wy
    exact ⟨hs_pair_product w tt ux,hs_pair_product w tt vy,
      ad_right w (an_group w) uv ux vy am_one_left⟩
  rintro ⟨tx,ty,xy⟩
  obtain ⟨_,ux,vy⟩ := (rr_probe_conserve w ru uv).mp ⟨⟨t,tx,ty⟩,xy⟩
  exact ⟨(L i x ki).mpr ux,(R m y jm).mpr vy⟩

/-- A direct criterion on arbitrary split families, with its
    specialization to the existing compact arithmetic readings. -/
def RRProbeSplit (Q : X → X → Prop) (e o : X) (K : X → X → X → Prop) : Prop :=
  (∀ t, Aligned Q e t → RRProbeColumns Q e o t) ∧
  (∀ u v, Aligned Q e u → IntrinsicSum Q u v e →
    (∀ t x y, (RRShared Q e o u v x y ∧ IntrinsicSum Q x y t) ↔
      (Aligned Q e t ∧ am_mul Q e o u t x ∧ am_mul Q e o v t y)) ∧
    (∀ t x y, SameRow Q t o → ((RRShared Q e o u v x y ∧ IntrinsicSum Q x y t) ↔
      (SameRow Q x o ∧ SameRow Q y o))) ∧
    (∀ a b x y t, Aligned Q e a → IntrinsicSum Q a b e → IntrinsicSum Q x y t →
      ¬ SameRow Q t o → RRShared Q e o u v x y → RRShared Q e o a b x y →
      SameRow Q u a ∧ SameRow Q v b) ∧
    (∀ h W, RRProbeRule Q e o u v h W ↔ (Aligned Q e h ∧ RRSplit Q e o u v h W)) ∧
    (∀ h W k j i m t x y, RRSplit Q e o u v h W → rc_count Q e o k → rc_count Q e o j →
      IntrinsicSum Q k e i → IntrinsicSum Q j e m → W k j t → W i j x → W k m y →
      IntrinsicSum Q x y t ∧ (RRShared Q e o u v x y ↔ Aligned Q e t))) ∧
  (∀ n c u v k j i m t x y, rc_count Q e o n → ro_positive Q e o n → K n n c →
    am_mul Q e o n u e → IntrinsicSum Q u v e → rc_count Q e o k → rc_count Q e o j →
    CutWeight Q e o K k j c t → IntrinsicSum Q k e i → IntrinsicSum Q j e m →
    ((CutWeight Q e o K i j c x ∧ CutWeight Q e o K k m c y) ↔
      (ap_value Q e o u t x ∧ ap_value Q e o v t y ∧ IntrinsicSum Q x y t)))

theorem rr_probe_split (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z) : RRProbeSplit Q e o K := by
  refine ⟨fun _ => rr_probe_columns w,?_,fun _ _ _ _ _ _ _ _ _ _ _ => rr_probe_cut w kc⟩
  intro u v ru uv
  exact ⟨fun _ _ _ => rr_probe_conserve w ru uv,fun _ _ _ => rr_probe_blank_step w ru uv,
    fun _ _ _ _ _ => rr_probe_recover w ru uv,fun _ _ => rr_probe_rule w ru uv,
    fun _ _ _ _ _ _ _ _ _ => rr_probe_children w ru uv⟩

#print axioms rr_probe_blank_step
#print axioms rr_probe_cut
#print axioms RRProbeSplit
#print axioms rr_probe_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

