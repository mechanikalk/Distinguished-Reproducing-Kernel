import BranchSharpSupport

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q M D P R S T : X → X → Prop}
variable {K L : X → X → X → Prop} {e o f a b c d n t u v x y z : X}

variable {A B U V W : X → X → Prop} {i j k m : X}
variable {F G H : (X → X → Prop) → Prop} {l p q h : X}
variable {Y Z C E : X → X → Prop}

/-- Add one split using the recovered count and product. -/
theorem branch_double_depth (w : rw_marked Q e o f M D P) :
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∃ j m, IntrinsicSum Q n e j ∧ IntrinsicSum Q d d m ∧ rpow_at Q e o t j m := by
  intro t n d two power
  obtain ⟨j,nj⟩ := (an_group w).reversible.toProbeSum.total n e
  obtain ⟨m,prod,_⟩ := am_total w (an_sum_axis w am_unit am_unit two) d
  exact ⟨j,m,nj,ad_right w (an_group w) two am_one_left am_one_left prod,rpow_succ power nj prod⟩

/-- Two further splits leave at least two tables outside any given
    one. Take its sibling and a child of its parent's sibling. -/
theorem branch_spare_parents (w : rw_marked Q e o f M D P) (ee : Q e e)
    (back : ∀ i j, Q i j ↔ Links L i j)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e)
    (turn : ∃ I, SameViews Q I ∧ ∀ i j, ReadThrough Q I I i j ↔ Links K i j) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    ∀ d m q, rc_count Q e o d → IntrinsicSum Q d d m → IntrinsicSum Q m m q →
      ∀ R A, level q R A → ∃ B C, level q R B ∧ level q R C ∧
        ¬ equal A B ∧ ¬ equal A C ∧ ¬ equal B C := by
  intro equal move stage level d m q hd dd mm R A a
  have hm := branch_add w hd hd dd
  obtain ⟨ha,z⟩ := (branch_project w m q hm mm R A).mp a
  obtain ⟨hz,y⟩ := (branch_project w d m hd dd R _).mp z
  obtain ⟨_,_,_,diff,rt⟩ := branch_crossing w ee back face sq miss A ha
  obtain ⟨alt,_,_,apart,other⟩ := branch_crossing w ee back face sq miss _ hz
  have b := (branch_root_level w m q hm mm R _ _ rt).mpr z
  have s := (branch_root_level w d m hd dd R _ _ other).mpr y
  obtain ⟨lift,up,_⟩ := branch_orientation w ee face turn
  have root := up _ alt
  have c := (branch_root_level w m q hm mm R _ _ root).mpr s
  refine ⟨_,_,b,c,diff,?_,?_⟩
  · exact fun eq => apart (branch_parent w ee _ _ A _ hz alt ⟨ha,fun _ _ => Iff.rfl⟩ root eq)
  exact fun eq => apart (branch_parent w ee _ _ _ _ hz alt rt root eq)

#print axioms branch_double_depth
#print axioms branch_spare_parents
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
