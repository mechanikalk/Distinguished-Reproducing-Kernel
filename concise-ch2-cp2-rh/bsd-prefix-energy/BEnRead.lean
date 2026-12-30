import BEnRun
import BEnUnit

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

/-- These three totals use the same coefficient reading, clearing count
    and endpoint. The last two take magnitudes only after the first scan. -/
def BEnRead (Q : X → X → Prop) (e o : X) (G : X → X → Prop) (n l v h g : X) : Prop :=
  BOScan Q e o (BSpSlice Q e o (BSmSize Q e o G) l) o n v ∧
  BOScan Q e o (BSmSize Q e o (BOScan Q e o (BSpSlice Q e o G l) o)) o n h ∧
  BOScan Q e o (BEnSquare Q e o (BSpSlice Q e o G l)) o n g

/-- All readings exist before asking which depths fade. In particular
    the common multiple may be prescribed. -/
theorem ben_read (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hn : rc_count Q e o n) (cover : BACovers Q e o n l) :
    ∃ v h g, BEnRead Q e o G n l v h g ∧ rc_count Q e o h ∧ rc_count Q e o g := by
  have ho : rc_count Q e o o := rc_null am_refl
  have someScan : ∃ v, BOScan Q e o (BSpSlice Q e o (BSmSize Q e o G) l) o n v := by
    refine rc_induct hn (fun i => Within Q e o i n →
      ∃ v, BOScan Q e o (BSpSlice Q e o (BSmSize Q e o G) l) o i v)
      (fun _ io _ => ⟨o,bo_start io am_refl⟩) ?_ (bo_inside w)
    intro i j hi ih ij jn
    obtain ⟨v,old⟩ := ih (within_trans w ⟨e,count_one w,ij⟩ jn)
    have hj := rc_succ hi ij
    have nj := roc_live w hi ij
    obtain ⟨q,hq,jq⟩ := cover j hj nj jn
    obtain ⟨y,fy⟩ := (bmag_size_data w data).1 j hj nj
    obtain ⟨z,qy,_⟩ := am_total w (cd_axis w hq) y
    obtain ⟨b,vz⟩ := (an_group w).reversible.toProbeSum.total v z
    exact ⟨b,bo_next hi old ij (.inl ⟨cd_zero w hj am_refl,z,⟨q,y,hq,jq,fy,qy⟩,vz⟩)⟩
  obtain ⟨v,scan⟩ := someScan
  have mul : am_mul Q e o o o o := am_zero_left
  obtain ⟨_,_,g,h,_,_,_,_,_,_,_,_,hg,hh,_,_,_,eg,wh,_⟩ :=
    ben_run (F:=BSpSlice Q e o G l) w ho ho ho mul mul mul
      (fun _ _ _ _ => ben_slice w)
      (fun _ _ _ _ _ _ ox => ⟨o,ho,bo_inside w,.inl ((am_zero w ox).mpr (.inl am_refl))⟩) scan
  exact ⟨v,h,g,⟨scan,wh,eg⟩,hh,hg⟩

/-- Neither the outer absolute values nor the squares permit a second
    choice of readings at the same endpoint. -/
theorem ben_same (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (left : BEnRead Q e o G n l v h g) (right : BEnRead Q e o G n l x y z) :
    SameRow Q v x ∧ SameRow Q h y ∧ SameRow Q g z :=
  ⟨bcn_mean_equal w (bmag_size_data w data) am_refl left.1 right.1,
    bpz_absolute w data left.2.1 right.2.1,ben_square_same w data left.2.2 right.2.2⟩

#print axioms BEnRead
#print axioms ben_read
#print axioms ben_same
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
