import SignedNameAcross
import SignedReversibleZero

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open EdgeTest Positive ScriptSign ReversalAxis

/-- Literal uniqueness of names on the axis already forces
    single-valuedness throughout the compact table. -/
theorem hs_name_axis (s : rax_solution (Links K) e K L)
    (dist : DistinctAxis (Links K) e) :
    ∀ x y z t, K x y z → K x y t → z=t := by
  obtain ⟨o,f,M,D,P,w,k,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  intro x y z t h j
  have hz := (k x y z).mp h
  have row := ac_compact_unique w hz ((k x y t).mp j)
  obtain ⟨a,_,b,c,_,bb,bc⟩ := hz
  obtain ⟨u,ru,uz⟩ := am_closed w bc (am_closed w bb (ad_axis w bb))
  exact (dist ru (am_rev uz)).trans (dist ru (am_rev (am_trans uz row))).symm

/-- Duplicate one transverse point and leave all old entries intact.
    The axis and all outputs retain unique names. The extra name
    cannot satisfy the original return at any choice of marks. -/
theorem hs_name_duplicate (s : rax_solution (Links K) e K L)
    (dist : DistinctAxis (Links K) e) :
    ∃ (U V : Option X → Option X → Option X → Prop) (F : Option X → X → Prop),
      rax_solution (Links U) (some e) U V ∧ DistinctAxis (Links U) (some e) ∧
      (∀ x y z t, U x y z → U x y t → z=t) ∧
      Bridge (Links U) (Links K) F ∧ ir_carry F U K ∧ ir_carry F V L ∧
      (∀ x, F (some x) x) ∧ ¬ Thin (Links U) ∧ ¬ WholeComparison U := by
  obtain ⟨o,f,M,D,P,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  have away : ¬ Aligned (Links K) e f := by
    intro aligned
    have zero : ap_value (Links K) e o f e o :=
      (hs_quiet_read w).mp (.inr w.2.2.2.1)
    exact af_live w ((am_is_zero w).mpr (ap_unique w (ap_scalar w aligned) zero))
  let read := fun a : Option X => a.getD f
  let F := fun (a : Option X) (x : X) => read a=x
  let U := fun a b c => K (read a) (read b) (read c)
  let V := fun a b c => L (read a) (read b) (read c)
  have left (a : Option X) : ∃ x, F a x := ⟨read a,rfl⟩
  have right (x : X) : ∃ a, F a x := ⟨some x,rfl⟩
  have carry (T : X → X → X → Prop) :
      ir_carry F (fun a b c => T (read a) (read b) (read c)) T := by
    intro a b c x y z ha hb hc
    change read a=x at ha
    change read b=y at hb
    change read c=z at hc
    cases ha
    cases hb
    cases hc
    exact Iff.rfl
  have k : ir_carry F U K := carry K
  have l : ir_carry F V L := carry L
  have d := tn_links left right k
  have de : F (some e) e := rfl
  have t := hs_name_pull s left right k l de
  have axis : DistinctAxis (Links U) (some e) := by
    intro a b ra ba
    have aa := (ir_aligned d de (show F a (read a) from rfl)).mp (rw_align ra)
    have row := (ir_push_row d (show F b (read b) from rfl)
      (show F a (read a) from rfl)).mpr
    have same : SameRow (Links K) (read b) (read a) := row ba
    obtain ⟨u,ru,ua⟩ := aa
    have eq : read b=read a :=
      (dist ru (am_trans same (am_rev ua))).trans (dist ru (am_rev ua)).symm
    have live : Aligned (Links K) e (read a) := ⟨u,ru,ua⟩
    have live' : Aligned (Links K) e (read b) := ⟨u,ru,am_trans ua (am_rev same)⟩
    cases a with
    | none => exact (away live).elim
    | some x =>
      cases b with
      | none => exact (away live').elim
      | some y => exact congrArg some eq
  have bad : ¬ Thin (Links U) := by
    intro thin
    have row := (ir_push_row d (show F none f from rfl) (show F (some f) f from rfl)).mpr am_refl
    exact thin row (fun eq => by cases eq)
  refine ⟨U,V,F,t,axis,hs_name_axis t axis,d,k,l,fun _ => rfl,bad,?_⟩
  intro whole
  obtain ⟨i,j,p,r⟩ := comparison_one.mp whole
  exact bad r.thin

/-- An inhabited example from the earlier point models. The two
    table readings survive an additional name for a transverse point. -/
theorem hs_name_obstruction :
    ∃ (Y : Type) (U V : Y → Y → Y → Prop) (i : Y),
      rax_solution (Links U) i U V ∧ DistinctAxis (Links U) i ∧
      (∀ x y z t, U x y z → U x y t → z=t) ∧
      rw_indexed (Links U) ∧ ¬ Thin (Links U) ∧ ¬ WholeComparison U := by
  obtain ⟨X,_,K,_,_,_,_,_,_,_,_,_,h,_⟩ := hs_point_examples
  obtain ⟨e,f,o,r⟩ := comparison_one.mp h.1
  have s := (hs_path_pair r).mp ((hs_point_paths r).mp h.2)
  obtain ⟨_,dist⟩ := (hs_name_at s).mp ⟨f,o,r⟩
  obtain ⟨U',V',F,t,axis,one,_,_,_,_,bad,no⟩ := hs_name_duplicate s dist
  exact ⟨Option X,U',V',some e,t,axis,one,hs_name_index t (fun a _ => one a (some e)),bad,no⟩

#print axioms hs_name_axis
#print axioms hs_name_duplicate
#print axioms hs_name_obstruction
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
