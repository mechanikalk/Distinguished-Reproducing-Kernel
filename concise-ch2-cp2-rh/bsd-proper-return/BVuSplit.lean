import BVuStep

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

/-- A thin starting row uses its own zero difference. Thus every
    calculation can be read in the same form, including length zero. -/
theorem bvu_split (w : rw_marked Q e o f M D P) (old : BVuBack Q e o G) :
    ∃ F H, BOData Q e o F ∧ BOData Q e o H ∧ BGeAdd Q e o F H G ∧
      BOThin Q e o H ∧ BVuBack Q e o (BODiv Q e o F) := by
  refine (old (fun R => BVuBack Q e o R ∧
    ∃ F H, BOData Q e o F ∧ BOData Q e o H ∧ BGeAdd Q e o F H R ∧
      BOThin Q e o H ∧ BVuBack Q e o (BODiv Q e o F)) ?_ ?_).2
  · intro R data thin
    obtain ⟨Z,blank,sub⟩ := bge_sub w data data
    exact ⟨bvu_start data thin,Z,R,blank,data,sub,thin,
      bvu_start (bo_repeat_data w blank) (bvu_zero w (bo_repeat_data w data)
        (bo_repeat_data w blank) (bpg_div_add w blank data data sub))⟩
  intro F H R src out data add thin ih
  exact ⟨bvu_step src out data add thin ih.1,F,H,src,out,add,thin,ih.1⟩

/-- Descend a pass without altering a single entry. -/
theorem bvu_down (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (old : BVuBack Q e o (BODiv Q e o G)) : BVuBack Q e o G := by
  obtain ⟨Z,blank,sub⟩ := bge_sub w data data
  exact bvu_step data blank data
    (fun n x y z hn nn nx ny nz => an_swap w (sub n y x z hn nn ny nx nz))
    (bvu_zero w data blank sub) old

theorem bvu_fade (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (fade : BOFades Q e o G i) : BVuBack Q e o G := by
  obtain ⟨H,path,thin⟩ := fade
  have both := path (fun _ F => BOData Q e o F ∧ (BVuBack Q e o F → BVuBack Q e o G))
    (fun _ _ => ⟨data,fun h => h⟩)
    (fun _ _ _ ih _ => ⟨bo_repeat_data w ih.1,fun h => ih.2 (bvu_down w ih.1 h)⟩)
  exact both.2 (bvu_start both.1 thin)

#print axioms bvu_split
#print axioms bvu_down
#print axioms bvu_fade
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
