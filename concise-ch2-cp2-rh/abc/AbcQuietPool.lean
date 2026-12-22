import AbcCommonLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s u v z W : X}

/-- Keep the first codes below u and shift the second codes by u.
    Even when the families overlap, a code can be read in only one interval. -/
theorem abc_quiet_union (w : rw_marked Q e o f M D P) {S T : X → Prop}
    (hu : rc_count Q e o u) (hv : rc_count Q e o v) (uv : IntrinsicSum Q u v z)
    (left : AbcSmoothCodes Q e o u S) (right : AbcSmoothCodes Q e o v T) :
    AbcSmoothCodes Q e o z (fun x => S x ∨ T x) := by
  obtain ⟨R,coverR,readR⟩ := left
  obtain ⟨A,coverA,readA⟩ := right
  have g := an_group w
  refine ⟨fun x i => (Smaller Q e o i u ∧ R x i) ∨
    ∃ j, rc_count Q e o j ∧ IntrinsicSum Q u j i ∧ A x j,?_,?_⟩
  · rintro x (sx|tx)
    · obtain ⟨i,hi,⟨d,hd,nd,id'⟩,xi⟩ := coverR x sx
      obtain ⟨k,dv⟩ := g.reversible.toProbeSum.total d v
      exact ⟨i,hi,⟨k,count_add w hd hv dv,abc_add_live w hd hv nd dv,az_rotate w id' dv uv⟩,
        .inl ⟨⟨d,hd,nd,id'⟩,xi⟩⟩
    obtain ⟨j,hj,⟨d,hd,nd,jd⟩,xj⟩ := coverA x tx
    obtain ⟨i,uj⟩ := g.reversible.toProbeSum.total u j
    have id' := an_swap w (az_rotate w (an_swap w jd) (an_swap w uj) (an_swap w uv))
    exact ⟨i,count_add w hu hj uj,⟨d,hd,nd,id'⟩,.inr ⟨j,hj,uj,xj⟩⟩
  rintro x y i j (⟨iu,xi⟩|⟨a,ha,ua,xa⟩) (⟨ju,yj⟩|⟨b,hb,ub,yb⟩) ij
  · exact readR x y i j xi yj ij
  · exact (read_no_back w iu ⟨b,hb,(ag_rows w am_refl am_refl (am_rev ij)).mp ub⟩).elim
  · exact (read_no_back w ju ⟨a,ha,(ag_rows w am_refl am_refl ij).mp ua⟩).elim
  exact readA x y a b xa yb (g.cancel ua ub ij)

/-- Add one interval of width W at each positive count through s.
    Only the last family needs a new coding relation at a successor. -/
theorem abc_quiet_pool (w : rw_marked Q e o f M D P) (T : X → X → Prop)
    (move : ∀ a b x, SameRow Q a b → T a x → T b x)
    (hW : rc_count Q e o W) (hs : rc_count Q e o s) (Ws : am_mul Q e o W s z)
    (each : ∀ a, rc_count Q e o a → (¬ SameRow Q a o) → Within Q e o a s →
      AbcSmoothCodes Q e o W (T a)) :
    AbcSmoothCodes Q e o z (fun x => ∃ a, rc_count Q e o a ∧ (¬ SameRow Q a o) ∧
      Within Q e o a s ∧ T a x) := by
  let part := fun i x => ∃ a, rc_count Q e o a ∧ (¬ SameRow Q a o) ∧ Within Q e o a i ∧ T a x
  refine rc_induct hs (fun i => ∀ y, am_mul Q e o W i y →
    (∀ a, rc_count Q e o a → (¬ SameRow Q a o) → Within Q e o a i →
      AbcSmoothCodes Q e o W (T a)) → AbcSmoothCodes Q e o y (part i)) ?_ ?_ z Ws each
  · intro i io y _ _
    refine ⟨fun _ _ => False,?_,fun _ _ _ _ h _ _ => h.elim⟩
    rintro x ⟨a,ha,na,⟨d,hd,ad⟩,_⟩
    exact (na (ro_proper w (roc_nonnegative w ha) (roc_nonnegative w hd)
      ((ag_rows w am_refl am_refl io).mp ad)).1).elim
  intro i j hi prev ij y Wy localCodes
  obtain ⟨b,hb,Wi⟩ := cd_mul w hW hi
  have old := prev b Wi (fun a ha na ai =>
    localCodes a ha na (within_trans w ai ⟨e,count_one w,ij⟩))
  have last := localCodes j (rc_succ hi ij) (roc_live w hi ij) (abc_within_self w j)
  have bW := ag_distrib w ij Wi (am_one_right w (cd_axis w hW)) Wy
  obtain ⟨R,cover,read⟩ := abc_quiet_union w hb hW bW old last
  refine ⟨R,?_,read⟩
  rintro x ⟨a,ha,na,aj,ax⟩
  rcases odd_upper w ij aj with ai|same
  · exact cover x (.inl ⟨a,ha,na,ai,ax⟩)
  exact cover x (.inr (move a j x same ax))

#print axioms abc_quiet_union
#print axioms abc_quiet_pool
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
