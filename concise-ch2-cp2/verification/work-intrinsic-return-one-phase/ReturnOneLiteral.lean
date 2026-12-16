import ReturnOneGrid
import ReturnOneInput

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
def op_observed (Q : X → X → Prop) (e o f : X) (B D : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ pt_table Q B ∧ pt_shift Q B o e ∧
  sx_quiet Q e f ∧ Bridge Q Q D ∧ D f e ∧
  (∀ x, (∃ t, Radial Q e t ∧ B x t) ∨ Q x e ∧
    (Radial Q e x ∨ ∃ t a V, Radial Q f t ∧ B x t ∧ Bridge Q Q V ∧ V x a ∧ Radial Q e a)) ∧
  ∃ P, op_grid Q e o D P

theorem op_observe : op_observed Q e o f B D ↔ pt_conditions Q e o f B D := by
  constructor
  · rintro ⟨sym,b,oe,q,d,fe,step,g⟩
    have test : ws_step Q e f (pt_shift Q B) := by
      intro x u xu
      rcases step x with ⟨t,r,xt⟩|⟨xe,rx|⟨t,a,V,r,xt,v,xa,ra⟩⟩
      · exact .inl ⟨t,r,(xu t).mp xt⟩
      · exact .inr ⟨xe,.inl rx⟩
      exact .inr ⟨xe,.inr ⟨t,a,V,r,(xu t).mp xt,v,xa,ra⟩⟩
    have w := op_fixed.mpr ⟨sym,pt_table_map b,oe,q,d,fe,test,g⟩
    exact ⟨sym,b,oe,q,d,fe,step,(pt_marked_grid.mp w).2.2.2.2.2.2.2⟩
  intro h
  have w := (pt_readback h).1
  obtain ⟨sym,b,oe,q,d,fe,s,_⟩ := h
  exact ⟨sym,b,oe,q,d,fe,s,(op_fixed.mp w).2.2.2.2.2.2.2⟩

/-- The only unpacking beyond definitional equality is the Bridge
    record for the transverse turn and for individual displacements. -/
theorem op_literal :
    Concise.ContactInput.phase Q ↔ ∃ e o M f D, op_observed Q e o f M D := by
  constructor
  · rintro ⟨e,o,M,f,D,sym,m,oe,q,⟨l,n,d⟩,fe,split,g⟩
    refine ⟨e,o,M,f,D,sym,m,oe,q,⟨l,n,d⟩,fe,?_,g⟩
    intro x
    rcases split x with hit|⟨xe,rx|⟨t,a,V,r,s,⟨i,j,p⟩,v,w⟩⟩
    · exact .inl hit
    · exact .inr ⟨xe,.inl rx⟩
    exact .inr ⟨xe,.inr ⟨t,a,V,r,s,⟨i,j,p⟩,v,w⟩⟩
  rintro ⟨e,o,M,f,D,sym,m,oe,q,d,fe,split,g⟩
  refine ⟨e,o,M,f,D,sym,m,oe,q,⟨d.left,d.right,fun a b => d.edge a b⟩,fe,?_,g⟩
  intro x
  rcases split x with hit|⟨xe,rx|⟨t,a,V,r,s,b,v,w⟩⟩
  · exact .inl hit
  · exact .inr ⟨xe,.inl rx⟩
  exact .inr ⟨xe,.inr ⟨t,a,V,r,s,⟨b.left,b.right,fun i j => b.edge i j⟩,v,w⟩⟩

theorem op_equivalent : Concise.ContactInput.phase Q ↔ Concise.ContactInput.squares Q := by
  apply op_literal.trans
  apply Iff.trans _ pt_squares.symm
  exact ⟨fun ⟨e,o,B,f,D,w⟩ => ⟨e,o,B,f,D,op_observe.mp w⟩,
    fun ⟨e,o,B,f,D,w⟩ => ⟨e,o,B,f,D,op_observe.mpr w⟩⟩

theorem op_prior : Concise.ContactInput.phase Q ↔ Concise.ContactInput.datum Q :=
  op_equivalent.trans ls_equivalent

theorem op_solution : Concise.ContactInput.phase Q ↔ ∃ e K L, rf_solution Q e K L :=
  op_equivalent.trans ls_solution

theorem op_strength {Z : Prop} :
    (∃ e K L, rf_solution Q e K L ∧ pure_record K (pure_record L Z)) ↔
    Concise.ContactInput.phase Q ∧ Z :=
  ls_strength.trans (and_congr op_equivalent.symm Iff.rfl)

theorem op_register :
    Concise.ContactInput.phase Q ↔
    ∃ e K L, rf_solution Q e K L ∧
      pure_record K (pure_record L (Concise.ContactInput.phase Q)) :=
  Iff.trans ⟨fun h => ⟨h,h⟩,And.left⟩ op_strength.symm

#print axioms op_observed
#print axioms op_observe
#print axioms op_literal
#print axioms op_equivalent
#print axioms op_prior
#print axioms op_solution
#print axioms op_strength
#print axioms op_register
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
