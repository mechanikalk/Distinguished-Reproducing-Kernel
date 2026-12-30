import BZkChange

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
variable {E₀ : X → Prop}

/-- Only the previous scan and its singleton deletion enter this test.
    Keep the signed inequality and the change in the surviving index sum. -/
def BZkMark (Q : X → X → Prop) (e o A B m q v p n : X) (G : X → X → Prop)
    (x y : X) : Prop :=
  ∃ a s t, BARead Q e o A B p (fun _ _ => False) a s ∧
    BSqAt Q e o A B m q v e p n t (BVInsert Q (fun _ _ => False) x y) G ∧
    ¬ SameRow Q t s

theorem bzk_one (w : rw_marked Q e o f M D P) (pair : BCeIn Q e o r x y) :
    BCeList Q e o r e (BVInsert Q (fun _ _ => False) x y) :=
  fun _ start step => step o e (fun _ _ => False) x y (start o am_refl)
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 pair
    (fun _ _ bad => bad.elim)

theorem bzk_point (w : rw_marked Q e o f M D P) :
    (∀ a b, BVInsert Q (fun _ _ => False) x y a b → BUPoint Q e o A B a b) ↔
      BUPoint Q e o A B x y := by
  refine ⟨fun pts => pts x y (.inr ⟨am_refl,am_refl⟩),?_⟩
  rintro pt _ _ (bad|⟨ax,by'⟩)
  · exact bad.elim
  exact bcu_move w pt (am_rev ax) (am_rev by')

/-- At a single endpoint a successful deletion with a changed position
    sum recovers the true check, hence all lists at this prime. -/
theorem bzk_mark (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (ar : Box Q e o A r) (br : Box Q e o B r)
    (mask : BUMask Q e o A B h) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (ij : IntrinsicSum Q i e j) (eight : BGbEight Q e m)
    (hp : CountPrime Q e o p) (wide : BCeWide Q e o r p)
    (hf : rc_count Q e o g) (fe : IntrinsicSum Q g e p)
    (fy : rpow_at Q e o g i q) (pv : rpow_at Q e o p j v)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (pair : BCeIn Q e o r x y) :
    BZkMark Q e o A B m q v p n G x y ↔
      BUPoint Q e o A B x y ∧ BSqFace Q e o A B m q v p n G := by
  have nil : BCeList Q e o r o (fun _ _ => False) := fun _ start _ => start o am_refl
  have fresh : BCuFresh Q (fun _ _ => False) x y := fun _ _ bad => bad.elim
  have list := bzk_one w pair
  constructor
  · rintro ⟨_,_,_,base,⟨a,d,b,u,read,ae,de,bq,obs⟩,changed⟩
    have pt := (bzk_change w hr ar br hp wide nil pair fresh base read).mp changed
    obtain ⟨l,_,_,split,exactly⟩ := bgb_list w hr ar br mask hp wide list
    have hA := be_integer w ar
    have hB := be_integer w br
    obtain ⟨N,grid,_⟩ := bu_count w hA hB hp
    have dl := (bsq_sum w hA hB hp grid split read ae).2
    have el := exactly.mpr ((bzk_point w).mpr pt)
    have eq := (an_group w).single de ((ag_rows w am_refl el am_refl).mpr dl)
    exact ⟨pt,bsq_face w mask path ij eight hp hf fe fy pv grid
      (am_move w bq eq am_refl am_refl) hn nn obs⟩
  rintro ⟨pt,face⟩
  obtain ⟨a,s,base⟩ := bsq_base w hr ar br hp wide nil
  obtain ⟨t,pass⟩ := (face r hr ar br wide e _ (count_one w) list).2.1.mpr
    ((bzk_point w).mpr pt)
  obtain ⟨_,_,_,_,read,_⟩ := id pass
  exact ⟨a,s,t,base,pass,(bzk_change w hr ar br hp wide nil pair fresh base read).mpr pt⟩

#print axioms BZkMark
#print axioms bzk_one
#print axioms bzk_point
#print axioms bzk_mark
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
