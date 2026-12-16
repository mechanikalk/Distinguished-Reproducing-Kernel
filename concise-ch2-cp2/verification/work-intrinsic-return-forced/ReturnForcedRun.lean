import ReturnForcedRepeat

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}


variable {L : X → X → X → Prop}

/-- Evaluate the supplied relation by the existing trial algorithm. -/
def fj_eval (Q : X → X → Prop) (e f o : X) :=
  let B := kp_seed Q e o
  SaturatedRead B e f (JointRead B e f o)

/-- Only pairs sharing e have to extend. The unit and every larger
    finite stage are recovered by the proof. -/
def fj_test (Q : X → X → Prop) (e f o : X) :=
  Trial (kp_seed Q e o) e f o ∧ Equivalent Q (Links (fj_eval Q e f o)) ∧
  ∀ x, ∃ T, cl_larger (fj_eval Q e f o) (fun z => z=e ∨ z=x) T

theorem fj_accept : po_keep Q e o L ↔ ∃ f, fj_test Q e f o ∧ L=fj_eval Q e f o := by
  apply fj_raw_criterion.trans
  constructor
  · rintro ⟨⟨f,w,rfl⟩,eq,g⟩
    exact ⟨f,⟨w,eq,g⟩,rfl⟩
  rintro ⟨f,⟨w,eq,g⟩,rfl⟩
  exact ⟨⟨f,w,rfl⟩,eq,g⟩

/-- On the original carrier the answer is a pair of tables. Row
    presentations allow aliases and either incoming polarity. -/
def fj_run (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop) :=
  DistinctAxis Q e ∧
  ∃ (Y : Type) (R : Y → Y → Prop) (G : X → Y → Prop) (E F O : Y),
    (Bridge Q R G ∨ Bridge Q (po_other R) G) ∧ G e E ∧ fj_test R E F O ∧
    ir_carry G K (fj_eval R E F O) ∧ ir_carry G L (sh_table (fj_eval R E F O))

theorem fj_run_iff : fj_run Q e K L ↔ po_observe Q e K L := by
  constructor
  · rintro ⟨p,Y,R,G,E,F,O,b,de,h,k,l⟩
    exact ⟨p,Y,R,G,E,O,_,b,de,fj_accept.mpr ⟨F,h,rfl⟩,k,l⟩
  rintro ⟨p,Y,R,G,E,O,T,b,de,h,k,l⟩
  obtain ⟨F,r,rfl⟩ := fj_accept.mp h
  exact ⟨p,Y,R,G,E,F,O,b,de,r,k,l⟩

theorem fj_solution : fj_datum Q ↔ ∃ e K L, fj_run Q e K L :=
  fj_exist.trans (exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => fj_run_iff.symm)

theorem fj_selection (q : fj_datum Q) :
    fj_run Q e K L ↔ DistinctAxis Q e ∧ po_unit_row Q e ∧
      Agree K (Dual Q e true) ∧ Agree L (Dual Q e false) :=
  fj_run_iff.trans (po_formula (fj_equiv.mp q))

theorem fj_again (h : fj_run Q e K L) :
    fj_datum Q ∧ fj_run (Links K) e K L ∧ fj_run (Links L) e K L ∧
    (∀ x z, ReadS K x x z ↔ z=e) ∧ (∀ x z, ReadS L x x z ↔ z=e) ∧
    Agree (ReadQ L) (ReadQ K) ∧ Agree (ReadS L) (ReadS K) := by
  have t := fj_run_iff.mp h
  obtain ⟨q,_,_,g,r⟩ := po_sound t
  obtain ⟨a,b,u,_⟩ := po_pole_meter g r
  obtain ⟨j,k⟩ := po_repeat t
  exact ⟨fj_equiv.mpr q,fj_run_iff.mpr j,fj_run_iff.mpr k,uf_meter g r,u,a,b⟩

theorem fj_record (h : fj_run Q e K L) (n m : Nat) :
    fold_record K n (fold_record L m
      (fj_datum Q ∧ fj_run Q e K L ∧ fj_run (Links K) e K L ∧ fj_run (Links L) e K L ∧
        (∀ (Y : Type) (R : Y → Y → Prop), fj_datum R ↔ ∃ i A B, fj_run R i A B) ∧
        (∀ (Y : Type) (R : Y → Y → Prop) (i j : Y) (B : Y → Y → Y → Prop),
          fj_cell R i j B → (fj_datum R ↔ fj_twice R i j)) ∧
        (∀ j P, (fold_record K j P ↔ P) ∧ (fold_record L j P ↔ P)))) := by
  have r := po_fold (fj_run_iff.mp h)
  obtain ⟨q,k,l,_⟩ := fj_again h
  exact (r n _).1.mpr ((r m _).2.mpr
    ⟨q,h,k,l,fun _ _ => fj_solution,fun _ _ _ _ _ b => (fj_repeat b).1,r⟩)

#print axioms fj_eval
#print axioms fj_test
#print axioms fj_accept
#print axioms fj_run
#print axioms fj_run_iff
#print axioms fj_solution
#print axioms fj_selection
#print axioms fj_again
#print axioms fj_record
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
