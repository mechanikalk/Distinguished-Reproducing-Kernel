import BQrGate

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

/-- Add signed comparisons with a common multiplier and a cost per
    contributing spacing. Nothing is charged at an omitted spacing. -/
theorem bqr_cost (w : rw_marked Q e o f M D P)
    (out : BOData Q e o H) (cnt : BOData Q e o I) (hk : rc_count Q e o k)
    (hl : rc_count Q e o l)
    (each : ∀ d a b c x y z, rc_count Q e o d → ¬ SameRow Q d o →
      G d a → H d b → I d c → am_mul Q e o k a x → am_mul Q e o l c y →
      IntrinsicSum Q b y z → Box Q e o x z)
    (left : BOScan Q e o G o n a) (right : BOScan Q e o H o n b)
    (count : BOScan Q e o I o n c) (ka : am_mul Q e o k a x) (lc : am_mul Q e o l c y)
    (byz : IntrinsicSum Q b y z) : Box Q e o x z := by
  refine left (fun n a => ∀ b c x y z, BOScan Q e o H o n b → BOScan Q e o I o n c →
    am_mul Q e o k a x → am_mul Q e o l c y → IntrinsicSum Q b y z → Box Q e o x z)
    ?_ ?_ b c x y z right count ka lc byz
  · intro d s do' so b c x y z scan tally ks lc byz
    have xo := (am_zero w ks).mpr (.inr so)
    have yo := (am_zero w lc).mpr (.inr (bk_empty w do' tally))
    have zo := am_trans (am_rev ((rc_add_zero w yo).mp byz)) (bk_empty w do' scan)
    exact ⟨z,rc_null zo,bo_inside w,.inl (am_trans xo (am_rev zo))⟩
  intro i d s u hi prev id step v t X' Y' Z' scan tally ku lt vy
  have plus := (an_group w).reversible.toProbeSum.total
  have hd := rc_succ hi id
  have nd := roc_live w hi id
  obtain ⟨_,j,dj,sj⟩ := step.resolve_right (fun no => no.1 (cd_zero w hd am_refl))
  obtain ⟨p,hp⟩ := bo_exists w out (rc_null am_refl) hi
  obtain ⟨q,hq⟩ := bo_exists w cnt (rc_null am_refl) hi
  obtain ⟨g,dg⟩ := out.1 d hd nd
  obtain ⟨h,dh⟩ := cnt.1 d hd nd
  obtain ⟨a₁,ks,_⟩ := am_total w (cd_axis w hk) s
  obtain ⟨b₁,lq,_⟩ := am_total w (cd_axis w hl) q
  obtain ⟨c₁,pb⟩ := plus p b₁
  obtain ⟨d₁,kj,_⟩ := am_total w (cd_axis w hk) j
  obtain ⟨x₁,lh,_⟩ := am_total w (cd_axis w hl) h
  obtain ⟨y₁,gx⟩ := plus g x₁
  exact be_plus w (prev p q a₁ b₁ c₁ hp hq ks lq pb)
    (each d j g h d₁ x₁ y₁ hd nd dj dg dh kj lh gx) (ag_distrib w sj ks kj ku)
    (bp_grid w (bk_next w out hi id hp dg scan)
      (ag_distrib w (bk_next w cnt hi id hq dh tally) lq lh lt) vy pb gx)

/-- The unit on a surviving spacing returns exactly its old signed
    total. The zero padding has no effect on either side of the box. -/
theorem bqr_charge (w : rw_marked Q e o f M D P) (hc : rc_count Q e o c)
    (hn : rc_count Q e o n) (cn : am_mul Q e o c n l)
    (atD : ∀ d v u x y z, rc_count Q e o d → ¬ SameRow Q d o →
      BKAt Q e o G n d v → BKAt Q e o (BAOnes Q e) n d u → am_mul Q e o k v x →
      am_mul Q e o c n y → IntrinsicSum Q u y z → Box Q e o x z)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (left : BLAt Q e o G (BFsKeep Q o (BQrOuter Q e o t) (BAOnes Q e)) n d a)
    (right : BLAt Q e o (BAOnes Q e) (BFsKeep Q o (BQrOuter Q e o t) (BAOnes Q e)) n d b)
    (count : BFsKeep Q o (BQrOuter Q e o t) (BAOnes Q e) d i)
    (ka : am_mul Q e o k a x) (li : am_mul Q e o l i y)
    (byz : IntrinsicSum Q b y z) : Box Q e o x z := by
  obtain ⟨g,v,dg,dv,gv⟩ := left
  obtain ⟨h,u,dh,du,hu⟩ := right
  rcases count with ⟨hit,ie⟩|⟨miss,io⟩
  · have ge := (dg.resolve_right (fun bad => bad.1 hit)).2
    have he := (dh.resolve_right (fun bad => bad.1 hit)).2
    have yl := am_congr w li (am_one_right w (cd_axis w (count_mul w hc hn cn))) am_refl ie
    exact atD d v u x y z hd nd dv du
      (am_move w ka am_refl (am_congr w gv am_one_left ge am_refl) am_refl)
      (am_move w cn am_refl am_refl (am_rev yl))
      ((ag_rows w (am_congr w hu am_one_left he am_refl) am_refl am_refl).mp byz)
  have go := (dg.resolve_left (fun bad => miss bad.1)).2
  have ho := (dh.resolve_left (fun bad => miss bad.1)).2
  have ao := (am_zero w gv).mpr (.inl go)
  have bo := (am_zero w hu).mpr (.inl ho)
  have yo := (am_zero w li).mpr (.inr io)
  have zo := am_trans (am_rev ((rc_add_zero w yo).mp byz)) bo
  exact ⟨z,rc_null zo,bo_inside w,.inl (am_trans ((am_zero w ka).mpr (.inr ao)) (am_rev zo))⟩

#print axioms bqr_cost
#print axioms bqr_charge
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
