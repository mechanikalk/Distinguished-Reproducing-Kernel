import BSqRead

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

/-- At one successful endpoint all list lengths and all lists
    in this box can be tested on the very same two signed totals. -/
theorem bsq_points (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (ar : Box Q e o A r) (br : Box Q e o B r)
    (mask : BUMask Q e o A B h) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (ij : IntrinsicSum Q i e j) (eight : BGbEight Q e m)
    (hp : CountPrime Q e o p) (wide : BCeWide Q e o r p)
    (hf : rc_count Q e o g) (fe : IntrinsicSum Q g e p)
    (fy : rpow_at Q e o g i q) (pv : rpow_at Q e o p j v)
    (grid : BUCount Q e o A B p N) (Nq : am_mul Q e o N q u)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (pass : BSqCheck Q e o m v u n
      (BODiv Q e o (BFsKeep Q o (fun x => ¬ BFsInside Q e o p x) G)))
    (hk : rc_count Q e o k) (list : BCeList Q e o r k F) :
    BSqAt Q e o A B m q v k p n s F G ↔
      (∀ x y, F x y → BUPoint Q e o A B x y) ∧ ∃ a, BARead Q e o A B p F a s := by
  have hA := be_integer w ar
  have hB := be_integer w br
  obtain ⟨l,_,_,split,exactly⟩ := bgb_list w hr ar br mask hp wide list
  obtain ⟨_,_,_,_,scan,ce⟩ := id grid
  have hc := (count_read_counts w scan).2.1
  have hN := rc_succ hc ce
  obtain ⟨hv,nv,hq,nq,hu,_⟩ := bgb_live w hp hf fe pv fy hN (roc_live w hc ce) Nq
  constructor
  · rintro ⟨a,d,b,z,read,ae,dk,bq,obs⟩
    obtain ⟨hd,dl⟩ := bsq_sum w hA hB hp grid split read ae
    have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
    have out := bo_repeat_data w (bfs_keep w data (bfs_neg (bfs_inside w hp.1)))
    have eq := bsq_dual w out eight hv nv hu
      (bgb_ceiling w hA hB hp hf fe ij pv fy grid Nq)
      (count_mul w (count_add w hd hk dk) hq bq) hn nn pass obs
    have Nb := (am_cancel w nq (aq_comm w Nq (cd_axis w hq)) (aq_comm w bq (cd_axis w hq))).mpr eq
    exact ⟨exactly.mp ((an_group w).cancel dk dl (am_rev Nb)),a,read⟩
  · rintro ⟨hits,a,read⟩
    obtain ⟨d,ae⟩ := (an_group w).reversible.toProbeSum.total a e
    have dl := (bsq_sum w hA hB hp grid split read ae).2
    exact ⟨a,d,N,u,read,ae,(ag_rows w am_refl (exactly.mpr hits) am_refl).mpr dl,Nq,pass⟩

#print axioms bsq_points
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
