import BLoBalance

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


/-- At the given endpoint all genuine lines test precisely the same
    inequality. It involves the actual grid count and the two totals. -/
theorem blo_scale (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (ar : Box Q e o A r) (br : Box Q e o B r)
    (mask : BUMask Q e o A B h) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (ij : IntrinsicSum Q i e j) (eight : BGbEight Q e m)
    (hp : CountPrime Q e o p) (wide : BCeWide Q e o r p)
    (hf : rc_count Q e o g) (fe : IntrinsicSum Q g e p)
    (fy : rpow_at Q e o g i q) (pv : rpow_at Q e o p j v)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (hs : rc_count Q e o s) (room : BLoRoom Q e o r s) (ws : BCeWide Q e o s p)
    (ab : BCeIn Q e o r a b)
    (triple : BZkOn Q e o r (BUPoint Q e o A B) a b x ∧
    BZkOn Q e o r (BUPoint Q e o A B) a b y ∧
    BZkOn Q e o r (BUPoint Q e o A B) a b z ∧
    ∃ u t, IntrinsicSum Q x y u ∧ IntrinsicSum Q u z t ∧ am_mul Q e o a a t)
    (grid : BUCount Q e o A B p N) (Nq : am_mul Q e o N q u) :
    BLoLine Q e o A B r m q v p n G a b x y z ↔
    BSqCheck Q e o m v u n
      (BODiv Q e o (BFsKeep Q o (fun x => ¬ BFsInside Q e o p x) G)) := by
  have test := blo_exact (x:=x) (y:=y) (z:=z) w hr ar br mask path ij eight hp wide hf fe fy pv hn nn hs room ws ab
  constructor
  · intro line
    have face := (test.mp line).1
    have nil : BCeList Q e o r o (fun _ _ => False) := fun _ start _ => start o am_refl
    obtain ⟨l,_,_,split,all⟩ := bgb_list w hr ar br mask hp wide nil
    obtain ⟨_,_,d,b',u',read,ae,de,bq,pass⟩ :=
      (face r hr ar br wide o _ (rc_null am_refl) nil).2.1.mpr (fun _ _ bad => bad.elim)
    have dl := (bsq_sum w (be_integer w ar) (be_integer w br) hp grid split read ae).2
    have ol := all.mpr (fun _ _ bad => bad.elim)
    have eq := (an_group w).single de ((ag_rows w am_refl ol am_refl).mpr dl)
    have uu := am_congr w bq Nq eq am_refl
    intro X' t a' z' r' s' total tri prod vt az mr
    exact pass X' t a' z' r' s' total tri (am_move w prod (am_rev uu) am_refl am_refl) vt az mr
  intro pass
  exact test.mpr ⟨bsq_face w mask path ij eight hp hf fe fy pv grid Nq hn nn pass,triple⟩

#print axioms blo_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
