import SignedExactScale
import SignedExactTableSlice

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same)
open Release RayCycle RowsTurn Temperature Ordered PolarCode Positive ScriptSign

variable {X : Type} {Q : X → X → Prop} {e o f : X} {K L : X → X → X → Prop}

/-- Reconstruction need only produce one entry, anywhere. Its unit
    must be the old unit. The rebuilt table is one face of the ordered
    solution even when the old table has other incorrect entries. -/
theorem hs_one_entry (d : Equivalent Q (Links K)) (unit : ConstantRow K o e)
    (back : ∀ x y, Aligned Q e x → am_mul Q e o e x y → y=x)
    {x y z : X} (hit : hs_rebuild K x y z) :
    DistinctAxis Q e ∧ ∃ A B, rax_solution Q e A B ∧
      (A=hs_rebuild K ∨ B=hs_rebuild K) ∧
      (∀ i j k, hs_rebuild (hs_rebuild K) i j k ↔ hs_rebuild K i j k) ∧
      ∀ U V, Concise.ContactInput.observe Q e U V ↔
        (∀ i j k, U i j k ↔ A i j k) ∧ (∀ i j k, V i j k ↔ B i j k) := by
  have pin : DistinctAxis Q e :=
    fun {_ _} p t => back _ _ (rw_align p) (hs_exact_name (am_rev t))
  have fixed := hs_rebuild_kept (hs_rebuild_valid hit).1
  obtain ⟨i,b,a,M,D,P,one,coh,w,_⟩ := hit
  have names := coh e ⟨o,unit⟩
  have ie : i=e := back _ _ am_unit (hs_exact_name
    (fun u => (d e u).trans ((names u).symm.trans (d i u).symm)))
  subst i
  have s := hs_lengths_solution w
  have compare := hs_rebuild_select s one coh
  refine ⟨pin,?_⟩
  rcases (hs_input_faces s).mp s with left|right
  · have q := (hs_input_faces (R := Q) s).mpr (.inl (fun u v => (d u v).trans (left u v)))
    have pair := hs_replace_tables q (compare.1 left) (fun _ _ _ => Iff.rfl)
    exact ⟨_,_,pair,.inl rfl,fixed,hs_exact_repeat pair Q ((hs_input_faces pair).mp pair)⟩
  have q := (hs_input_faces (R := Q) s).mpr (.inr (fun u v => (d u v).trans (right u v)))
  have pair := hs_replace_tables q (fun _ _ _ => Iff.rfl) (compare.2 right)
  exact ⟨_,_,pair,.inr rfl,fixed,hs_exact_repeat pair Q ((hs_input_faces pair).mp pair)⟩

/-- It suffices for the constant row to reproduce the unit on its own
    diagonal. The forward implication uses actual whole reconstruction.
    The reverse implication does not assume agreement anywhere else. -/
theorem hs_one_datum :
    Concise.ContactInput.datum Q ↔
    ∃ K o e, Equivalent Q (Links K) ∧ ConstantRow K o e ∧
      (∀ x y, Aligned Q e x → am_mul Q e o e x y → y=x) ∧ hs_rebuild K o o e := by
  constructor
  · intro datum
    obtain ⟨K,o,e,d,u,fixed,step⟩ := hs_exact_scale_datum.mp datum
    have neutral := (hs_exact_scale_test d u fixed).2.1.mp step
    exact ⟨K,o,e,d,u,fun x y ax m => (neutral x y ax).mp ⟨e,u e,m⟩,(fixed o o e).mpr (u o)⟩
  rintro ⟨K,o,e,d,u,back,hit⟩
  obtain ⟨pin,A,B,pair,_⟩ := hs_one_entry d u back hit
  exact hs_exact_criterion.mpr ⟨e,A,B,pair,pin⟩

/-- Exact recovery at neutral displacement is already local, even if
    the unrestricted return test has not supplied an outside point. -/
theorem hs_one_local (test : hs_exact_local Q e o) :
    ∀ x y, Aligned Q e x →
      (am_mul Q e o e x y ↔ y=x) ∧ (am_mul Q e o e y x ↔ y=x) := by
  obtain ⟨_,off,_,prod,inv⟩ := hs_exact_local_base test
  have live : e ≠ o := fun eq => off (eq.symm ▸ hs_col_blank test.2.1)
  obtain ⟨b,_,_,one,_,flip⟩ := inv e am_unit live
  have eb := (one e).mp am_one_left
  subst b
  intro x y ax
  obtain ⟨c,_,exactly,_⟩ := prod e x am_unit ax
  have xc := (exactly x).mp am_one_left
  subst c
  exact ⟨exactly y,(flip y x).trans (exactly y)⟩

/-- On these restrictions, the reconstructed graph is exactly the
    old graph guarded by the proposition. All scalar names still return
    unchanged. A hypothetical missing old value leads to contradiction. -/
theorem hs_one_slice {Z : Prop} (r : ReturnsAt K e f o)
    (h : hs_exact_exchange (Links K) e o) (nn : ¬ ¬ Z) :
    let Y := {x // Aligned (Links K) e x ∨ Z}
    let R := hs_exact_slice (Links K) e Z
    let U := fun x y z : Y => K x.val y.val z.val
    ∃ a b : Y, a.val=e ∧ b.val=o ∧ ConstantRow U b a ∧
      (∀ x y, Aligned R a x → (am_mul R a b a x y ↔ y=x) ∧ (am_mul R a b a y x ↔ y=x)) ∧
      (∀ x y z, hs_rebuild U x y z ↔ U x y z ∧ Z) ∧
      (¬ ¬ ∀ x y z, hs_rebuild U x y z ↔ U x y z) ∧
      (hs_rebuild U b b a ↔ Z) ∧ ((∃ x y z, hs_rebuild U x y z) ↔ Z) := by
  intro Y R U
  obtain ⟨a,b,ea,ob,test,d,u,_,_,_,_,_,_,pair,_⟩ := hs_exact_table_restrict r h nn
  have neutral := hs_one_local test
  have keep (v : Z) := hs_rebuild_kept (hs_face_of (pair.mpr v)).1
  have recover {x y z : Y} (hit : hs_rebuild U x y z) : Z := by
    obtain ⟨pin,A,B,s,_⟩ := hs_one_entry d u (fun x y ax => (neutral x y ax).1.mp) hit
    exact (hs_exact_slice_truth h Z).mp (hs_exact_criterion.mpr ⟨a,A,B,s,pin⟩)
  have blank (v : Z) : hs_rebuild U b b a := (keep v b b a).mpr (u b)
  refine ⟨a,b,ea,ob,u,neutral,?_,fun no => nn (fun v => no (keep v)),⟨recover,blank⟩,
    fun ⟨_,_,_,hit⟩ => recover hit,fun v => ⟨b,b,a,blank v⟩⟩
  exact fun x y z => ⟨fun hit => ⟨(keep (recover hit) x y z).mp hit,recover hit⟩,
    fun both => (keep both.2 x y z).mpr both.1⟩

#print axioms hs_one_entry
#print axioms hs_one_datum
#print axioms hs_one_local
#print axioms hs_one_slice
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
