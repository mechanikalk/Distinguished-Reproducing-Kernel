import BLoRoom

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

variable {σ : X}

/-- Every actual position has the same reading as the first coordinate
    advanced by one. The second coordinate contributes a multiple of p. -/
theorem blo_cell (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (cell : BVCell Q e o p x y t) (xe : IntrinsicSum Q x e z) :
    BVAt Q e o p z t := by
  obtain ⟨a,b,⟨l,le,hb,_,_,u,pb,ua⟩,_,_,xa,_⟩ := cell
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have pe : ¬ CountDvd Q e o p e := by
    rintro ⟨_,hd,pd⟩
    exact hp.2.2.1 (factor_one w hp.1 hd pd).1
  have uo : BVAt Q e o p u o := ⟨u,(zero u).1,e,b,u,count_one w,pe,.inl hb,am_one_left,pb⟩
  have ou := bv_diff w hp uo (bv_equal w hp am_refl) (zero u).2 (zero u).1
  exact bv_add w hp (bv_add w hp ou xa (zero x).1 ua) (bv_equal w hp am_refl) xe le

/-- A successful deletion on a calibrated grid measures x + 1, including
    the case where that residue is zero. -/
theorem blo_loss (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (ar : Box Q e o A r) (br : Box Q e o B r)
    (hp : CountPrime Q e o p) (wide : BCeWide Q e o r p)
    (base : BARead Q e o A B p (fun _ _ => False) c σ)
    (face : BSqFace Q e o A B m q v p n G) (pair : BCeIn Q e o r x y)
    (pass : BSqAt Q e o A B m q v e p n t (BVInsert Q (fun _ _ => False) x y) G)
    (td : IntrinsicSum Q t d σ) (xe : IntrinsicSum Q x e z) :
    BUPoint Q e o A B x y ∧ BVAt Q e o p z d := by
  obtain ⟨pts,_,read⟩ :=
    ((face r hr ar br wide e _ (count_one w) (bzk_one w pair)).1 t).mp pass
  have pt := (bzk_point w).mp pts
  have nil : BCeList Q e o r o (fun _ _ => False) := fun _ start _ => start o am_refl
  have fresh : BCuFresh Q (fun _ _ => False) x y := fun _ _ bad => bad.elim
  obtain ⟨_,_,_,next,cell,_,ti⟩ := bsq_delete w hr ar br hp wide nil pair pt fresh base
  have si := (ag_rows w (ba_single w next read).2 am_refl am_refl).mp ti
  exact ⟨pt,bv_at_move w (blo_cell w hp cell xe) am_refl ((an_group w).cancel si td am_refl)⟩

#print axioms blo_cell
#print axioms blo_loss
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
