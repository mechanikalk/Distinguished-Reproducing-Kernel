import ReturnRowLiteral
import ReturnRowIndex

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

variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
variable {L : X → X → X → Prop}
/-- The response, polarity and both actual tables of the old solution.
    Only the separate check on equality of axis names has been left out. -/
def rw_solution (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop) :=
  ∃ (Y : Type) (R : Y → Y → Prop) (G : X → Y → Prop) (E O : Y)
    (A : Y → Y → Y → Y → Prop),
    (Bridge Q R G ∨ Bridge Q (rf_other R A) G) ∧ G e E ∧ rf_law R E O ∧ rf_exact R A ∧
    ir_carry G K (rf_value R A E) ∧ ir_carry G L (rf_partner R A E)

theorem rw_split : rf_solution Q e K L ↔ DistinctAxis Q e ∧ rw_solution Q e K L := Iff.rfl

theorem rw_via_frame (d : Bridge Q R F) (de : F e E)
    {N' : Y → Y → Prop} (fr : sgl_frame R E O N') (ok : Concise.ContactInput.datum R) :
    rw_at Q e ∧ rw_indexed Q := by
  obtain ⟨U,V,_,_,_,_,_,_,s,_⟩ := pure_marked ok fr
  exact ⟨rw_transfer d.flip de (rw_pointed.mp ⟨U,V,s⟩).1,rw_indices d (rw_index_of_frame fr)⟩

/-- Both directions of the polarity choice yield the row condition
    and an actual system of codes. No initial name is required to be unique. -/
theorem rw_read (sol : rw_solution Q e K L) : rw_at Q e ∧ rw_indexed Q := by
  obtain ⟨Y,R,G,E,O,A,side,de,law,exactA,_,_⟩ := sol
  obtain ⟨I,st⟩ := ev_forward (rf_forward law).1
  have fr := (pure_frame st).mp (cor_full law st)
  have ok := pure_datum st (cor_full law st)
  rcases side with d|d
  · exact rw_via_frame d de fr ok
  have rev : Bridge Q (po_flip R O) G :=
    ⟨d.left,d.right,fun x y => (d.edge x y).trans (pure_lift_cycle st exactA _ _).symm⟩
  obtain ⟨b,c⟩ := pure_back_flip st fr ok
  exact rw_via_frame rev de b c

variable {C' D' : Y → Y → Y → Prop}

theorem rw_pull (d : Bridge Q R F) (de : F e E)
    (sol : rw_solution R E C' D') (left : ir_carry F K C') (right : ir_carry F L D') :
    rw_solution Q e K L := by
  obtain ⟨Z,S,V,I',O',A,side,hit,law,exactA,u,v⟩ := sol
  refine ⟨Z,S,fun x z => ∃ y, F x y ∧ V y z,I',O',A,
    side.imp (rw_compose d) (rw_compose d),⟨_,de,hit⟩,law,exactA,?_,?_⟩
  · rintro _ _ _ _ _ _ ⟨_,a,i⟩ ⟨_,b,j⟩ ⟨_,c,k⟩
    exact (left a b c).trans (u i j k)
  rintro _ _ _ _ _ _ ⟨_,a,i⟩ ⟨_,b,j⟩ ⟨_,c,k⟩
  exact (right a b c).trans (v i j k)

theorem rw_on (d : Bridge Q R F) (de : F e E)
    (sep : ∀ a b, SameRow R a b → a=b) (h : rw_at Q e) :
    ∃ K L C' D', rw_solution Q e K L ∧ rf_solution R E C' D' ∧
      ir_carry F K C' ∧ ir_carry F L D' := by
  have dist : DistinctAxis R E := fun _ row => sep _ _ row
  obtain ⟨C,D,s⟩ := rw_pointed.mpr ⟨rw_transfer d de h,dist⟩
  have single : ∀ {x a b}, F x a → F x b → a=b := fun u v => sep _ _ (d.same_row u v)
  obtain ⟨K,k⟩ := pure_lift_table (G := F) single C
  obtain ⟨L,l⟩ := pure_lift_table (G := F) single D
  exact ⟨K,L,C,D,rw_pull d de (rw_split.mp s).2 k l,s,k,l⟩

theorem rw_sym (h : rw_at Q e) : ∀ x y, Q x y → Q y x := by
  obtain ⟨_,_,_,_,_,w⟩ := h
  exact w.1

theorem rw_solve (h : rw_at Q e) (idx : rw_indexed Q) : ∃ K L, rw_solution Q e K L := by
  obtain ⟨Y,R,F,d,sep⟩ := rw_construct (rw_sym h) idx
  obtain ⟨E,de⟩ := d.left e
  obtain ⟨K,L,_,_,s,_⟩ := rw_on d de sep h
  exact ⟨K,L,s⟩

theorem rw_answer : (∃ K L, rw_solution Q e K L) ↔ rw_at Q e ∧ rw_indexed Q :=
  ⟨fun ⟨_,_,s⟩ => rw_read s,fun ⟨h,c⟩ => rw_solve h c⟩

theorem rw_answer_iff :
    (∃ e K L, rw_solution Q e K L) ↔ Concise.ContactInput.rows Q ∧ rw_indexed Q := by
  constructor
  · rintro ⟨e,_,_,s⟩
    have h := rw_read s
    exact ⟨rw_literal.mpr ⟨e,h.1⟩,h.2⟩
  rintro ⟨ok,idx⟩
  obtain ⟨e,h⟩ := rw_literal.mp ok
  exact ⟨e,rw_solve h idx⟩

theorem rw_bridge_iff (d : Bridge Q R F) (de : F e E) :
    (∃ K L, rw_solution Q e K L) ↔ ∃ C' D', rw_solution R E C' D' :=
  rw_answer.trans ((and_congr (rw_invariant d de)
    ⟨rw_indices d.flip,rw_indices d⟩).trans rw_answer.symm)

#print axioms rw_solution
#print axioms rw_split
#print axioms rw_via_frame
#print axioms rw_read
#print axioms rw_pull
#print axioms rw_on
#print axioms rw_sym
#print axioms rw_solve
#print axioms rw_answer
#print axioms rw_answer_iff
#print axioms rw_bridge_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
