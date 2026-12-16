import ReturnFocusBasis
import ReturnFocusChart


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

theorem fc_balance (r : ReturnsAt K e f o) :
    fc_basis (Links K) e o ↔ fc_points (Links K) e o ∧ fc_double (Links K) e :=
  fc_iff.trans (ct_marked.symm.trans ((ct_balance r).trans
    (and_congr (fc_point_heat r).symm (fc_point_pair r).symm)))

/-- The local tests produce a separated chart, both tables, and the
    two generators with no input choice of form signs or orientation. -/
theorem fc_solution (h : fc_basis Q e o) :
    ∃ (Y : Type) (R : Y → Y → Prop) (G : X → Y → Prop) (E F O : Y) (st : Start R E F O),
      let K := Dual R E true
      let L := Dual R E false
      let p := (sx_dual st).1.spine
      Bridge Q R G ∧ G e E ∧ G o O ∧ (∀ p q, SameRow R p q → p=q) ∧
      (∀ sign, ir_carry G (Dual Q e sign) (Dual R E sign)) ∧
      Partners K L E F O ∧ IntrinsicChart K E F O ∧ PointLogic K ∧ cl_datum K ∧
      (∀ x, ∃ w, Temperature.Response K E F x 3 2 w) ∧
      (∃ x, mi_grow R x) ∧ mi_two R ∧ ct_pair p ∧
      ∃ I, ordered_phase p I ∧ ¬ polar_code_eq (polar_code_star p I) I ∧
        mi_quarter p (I,polar_code_zero p) ∧ ordered_products p (ordered_scale p I) :=
  ct_solution (ct_marked.mpr (fc_iff.mp h))


/-- Rebuilding preserves the local criterion, both projective
    measurements and the proof-recording rule at every stage. -/
theorem fc_feedback (h : fc_basis Q e o) :
    let K := Dual Q e true
    Equivalent Q (Links K) ∧ fc_basis (Links K) e o ∧ Agree (Seed.Rebuild K) K ∧
    (∀ sign, Agree (Dual Q e sign) (Dual (Links K) e sign)) ∧
    Agree (ReadQ K) (Projective.quadrance Q e true) ∧
    Agree (ReadS K) (Projective.spread Q e true) ∧
    ∀ n, fold_record K n (fc_basis Q e o ∧ (fc_basis Q e o ↔ ir_base Q e o ∧ sc_cycle Q e o) ∧
      fc_basis (Links K) e o ∧ (∀ m : Nat, ∀ P : Prop, fold_record K m P ↔ P)) := by
  obtain ⟨g,_,_,syn⟩ := ct_global (ct_marked.mpr (fc_iff.mp h))
  obtain ⟨s,b,t,out,fix,k,q,v⟩ := ex_feedback g syn
  have again := fc_iff.mpr ⟨b,(ex_sync_iff b).mp t⟩
  exact ⟨s,again,fix,out,q,v,fun n => (ir_fold k n _).mpr ⟨h,fc_iff,again,ir_fold k⟩⟩

/-- A closed witness, including redundant names and both operators. -/
theorem fc_example :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X),
      let K := Dual Q e true
      fc_basis Q e o ∧ Origin Q o ∧ ¬ Thin Q ∧
      Equivalent Q (Links K) ∧ fc_basis (Links K) e o ∧ Agree (Seed.Rebuild K) K ∧
      (∀ sign, Agree (Dual Q e sign) (Dual (Links K) e sign)) ∧
      (∃ (Y : Type) (R : Y → Y → Prop) (G : X → Y → Prop) (E F O : Y) (st : Start R E F O),
        let A := Dual R E true
        Bridge Q R G ∧ IntrinsicChart A E F O ∧ PointLogic A ∧ cl_datum A ∧
        (∀ x, ∃ w, Temperature.Response A E F x 3 2 w) ∧
        ct_pair (sx_dual st).1.spine ∧ ∃ u, mi_quarter (sx_dual st).1.spine u) ∧
      ∀ n, let S := Growth.Stage K n
           let T := Growth.Stage K (n+1)
           fold_record K n (fc_basis Q e o ∧ (fc_basis Q e o ↔ ir_base Q e o ∧ sc_cycle Q e o)) ∧
           (∀ x y z, S x → S y → S z → (Growth.Seen K T x y z ↔ Growth.Seen K S x y z)) ∧
           (∀ x, Range.Hull K S x → Range.Hull K T x) ∧
           ∃ m z, S m ∧ Growth.Seen K T m m z ∧ ¬ Range.Hull K S z := by
  obtain ⟨X,Q,e,o,g,c,bad,_⟩ := ir_example
  have h := fc_iff.mpr ⟨g,c⟩
  have syn := (ex_sync_iff g).mpr c
  obtain ⟨s,t,fix,out,_⟩ := fc_feedback h
  obtain ⟨Y,R,G,E,F,O,st,d,_,_,_,_,_,chart,logic,full,heat,_,_,pair,_,_,_,u,_⟩ :=
    fc_solution h
  exact ⟨X,Q,e,o,h,g.2.1,bad,s,t,fix,out,
    ⟨Y,R,G,E,F,O,st,d,chart,logic,full,heat,pair,_,u⟩,
    fun n => ⟨(ir_fold (ir_reproduce g c) n _).mpr ⟨h,fc_iff⟩,ex_generated g syn n⟩⟩

#print axioms fc_balance
#print axioms fc_solution
#print axioms fc_feedback
#print axioms fc_example
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
