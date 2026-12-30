import OPDualSeparate

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {A B : X → X → Prop}

/-- The two observations independently recognize the column return.
    The input and the motion are fixed before either test. -/
theorem op_dual_test (w : rw_marked Q e o f M D P)
    (kr : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lr : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (hi : Turn Q e o i) :
    ∀ x p A B, rc_count Q e o x → rc_count Q e o p → pmv_pair Q A B → A e p →
      (OPCompactMark Q K x p A ↔ OPColumnReturn Q e i x p) ∧
      (OPPartnerMark Q e o L x A ↔ OPColumnReturn Q e i x p) := by
  intro x p A B hx hp pair ep
  obtain ⟨a,ha,xx⟩ := cd_mul w hx hx
  obtain ⟨n,ae⟩ := (an_group w).reversible.toProbeSum.total a e
  have hn := rc_succ ha ae
  obtain ⟨b,hb,nn⟩ := cd_mul w hn hn
  obtain ⟨c,_,nc⟩ := cd_mul w hn hb
  obtain ⟨kc,lc⟩ := op_dual_read w hx xx ae nn nc
  have back : SameRow Q p n ↔ OPColumnReturn Q e i x p :=
    (show SameRow Q p n ↔ SameRow Q n p from ⟨am_rev,am_rev⟩).trans
      (op_column_return w hi hx xx ae p).symm
  exact ⟨(op_compact_mark w kr pair ep hp hn nn nc kc).trans back,
    (op_partner_mark w lr pair ep hp hn nn nc lc).trans back⟩

/-- Both readings can agree while the image they select sits
    strictly inside a different immediate image. Both miss z. -/
theorem op_dual_strict (w : rw_marked Q e o f M D P)
    (kr : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lr : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (hi : Turn Q e o i) :
    ∀ z, rc_count Q e o z → (¬ SameRow Q z o) →
      ∃ x n p A B C E, rc_count Q e o x ∧ rc_count Q e o n ∧ CountEven Q e o x ∧
        pmv_pair Q A B ∧ A e n ∧ OPCompactMark Q K x n A ∧ OPPartnerMark Q e o L x A ∧
        pmv_pair Q C E ∧ C e p ∧
        ImmediateRowImage Q (rc_count Q e o) (RowMoved Q (rc_count Q e o) C) ∧
        Inside (RowMoved Q (rc_count Q e o) A) (RowMoved Q (rc_count Q e o) C) ∧
        (¬ RowMoved Q (rc_count Q e o) A p) ∧ (¬ RowMoved Q (rc_count Q e o) C z) ∧
        (¬ RowMoved Q (rc_count Q e o) A z) ∧
        ¬ ImmediateRowImage Q (rc_count Q e o) (RowMoved Q (rc_count Q e o) A) := by
  intro z hz nz
  obtain ⟨x,n,p,A,B,C,E,hx,hn,even,ret,ab,en,ce,ep,imm,sub,miss,cz,gap⟩ :=
    op_dual_separate w hi hz nz
  obtain ⟨left,right⟩ := op_dual_test w kr lr hi x n A B hx hn ab en
  exact ⟨x,n,p,A,B,C,E,hx,hn,even,ab,en,left.mpr (ret i hi),right.mpr (ret i hi),
    ce,ep,imm,sub,miss,cz,fun az => cz (sub az),gap⟩

#print axioms op_dual_test
#print axioms op_dual_strict
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
