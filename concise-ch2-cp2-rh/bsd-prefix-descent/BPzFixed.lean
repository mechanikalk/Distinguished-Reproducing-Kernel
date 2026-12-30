import BPzBound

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

/-- For any allowed clearing row, all four readings exist and each
    is fixed up to row agreement. The signed comparisons refer to
    precisely those same readings. -/
def BPzFixed (Q : X → X → Prop) (e o : X) (G : X → X → Prop) : Prop :=
  ∀ n l, rc_count Q e o n → rc_count Q e o l → BACovers Q e o n l →
    ∃ p a u g m, BOScan Q e o (BSpSlice Q e o G l) o n p ∧
      BOTotal Q e o (BSpSlice Q e o G l) n a ∧
      BOScan Q e o (BSmSize Q e o (BOScan Q e o (BSpSlice Q e o G l) o)) o n u ∧
      BPzWeight Q e o G n l n g ∧ Box Q e o a u ∧ am_mul Q e o n u m ∧ Within Q e o g m ∧
      (∀ v z, BOTotal Q e o (BODiv Q e o G) n v → am_mul Q e o l v z → Box Q e o z g) ∧
      (∀ x, BOScan Q e o (BSpSlice Q e o G l) o n x → SameRow Q p x) ∧
      (∀ x, BOTotal Q e o (BSpSlice Q e o G l) n x → SameRow Q a x) ∧
      (∀ x, BOScan Q e o (BSmSize Q e o (BOScan Q e o (BSpSlice Q e o G l) o)) o n x →
        SameRow Q u x) ∧
      ∀ x, BPzWeight Q e o G n l n x → SameRow Q g x

theorem bpz_fixed (w : rw_marked Q e o f M D P) (data : BOData Q e o G) :
    BPzFixed Q e o G := by
  intro n l hn hl cover
  obtain ⟨a,read⟩ := bcn_average_read w data hn cover
  have hit : ∃ p, BOScan Q e o (BSpSlice Q e o G l) o n p := by
    rcases bo_cases (F := BOScan Q e o (BSpSlice Q e o G l) o) read with
      ⟨no,_⟩|⟨_,_,_,_,_,step⟩
    · exact ⟨o,bo_start no am_refl⟩
    obtain ⟨_,p,scan,_⟩ := step.resolve_right (fun no => no.1 (cd_zero w hn am_refl))
    exact ⟨p,scan⟩
  obtain ⟨p,scan⟩ := hit
  obtain ⟨u,abs,box⟩ := bpz_prefix w data hl hn cover read
  obtain ⟨v,total⟩ := bo_exists w (bo_sum_data w (bo_repeat_data w data)) (rc_null am_refl) hn
  obtain ⟨_,lv,_⟩ := am_total w (cd_axis w hl) v
  obtain ⟨g,_,m,weight,_,_,other,_,nu,gm⟩ := bpz_read w data hn hl cover total lv
  refine ⟨p,a,u,g,m,scan,read,abs,weight,box,
    am_move w nu am_refl (bpz_absolute w data other abs) am_refl,gm,?_,
    fun _ => bpz_unique w data hl hn scan,fun _ => bpz_total w data hl hn read,
    fun _ => bpz_absolute w data abs,fun _ => bpz_weight w data hn weight⟩
  intro b z signed lb
  obtain ⟨_,_,_,again,_,bound,_⟩ := bpz_read w data hn hl cover signed lb
  exact be_extent w ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr
    (bpz_weight w data hn again weight)⟩ bound

#print axioms BPzFixed
#print axioms bpz_fixed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
