import RHReadingSplitMotion
import RHRepeatGrowth

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.Split
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
open Concise.ClaudeModel Concise.ClaudeModel.Fld

/-- A point hits the unit but cannot hit any member of its own
    direction. The construction uses only a square root of minus one. -/
theorem isotropic {F : Type} [Fld F] (i : F) (sq : i * i = -𝟙) :
    ∃ x : Pt F, bilinear x pe ∧ ∀ t, Aligned bilinear x t → ¬ bilinear x t := by
  refine ⟨(𝟙,i),?_,?_⟩
  · unfold bilinear
    fring [pe]
  intro t xt hit
  have live : ((𝟙,i) : Pt F) ≠ po := fun eq => Fld.one_ne_zero (congrArg Prod.fst eq)
  obtain ⟨c,eq⟩ := dep live (radial_det (aligned.mp xt))
  cases eq
  have val : 𝟙 * (sm c (𝟙,i)).1 + i * (sm c (𝟙,i)).2 = c * (𝟙 + i * i) := by fring [sm]
  rw [sq,addN,mul_zero] at val
  exact Fld.one_ne_zero (val.symm.trans hit).symm

open Concise.FieldModel.Euclid (Complex)

theorem squares : ∀ a : Complex, ∃ b : Complex, b * b = a :=
  hs_complex_squares FieldModel.Euclid.stable FieldModel.Euclid.total

theorem run : Contact.Reproduce (bilinear (F := Complex)) pe :=
  (repeat_iff symmetric loop rotation across blank slide shift_blank).mpr (close squares)

/-- Every conjunct of the directional criterion up to placement, on
    the same constructed infinite plane and at the same unit. -/
theorem raw :
    let Q := bilinear (F := Complex)
    (∀ x y, Q x y → Q y x) ∧ Q pe pe ∧ Contact.Reproduce Q pe ∧
    (∀ x, ∃ a, Contact.A Q pe a ∧ Contact.Agree Q pe x a) ∧
    ∃ R S f j, ContactTransport Q R S ∧ R f pe ∧ R pe j ∧ Q j j ∧
      (∀ x u, R x u → ∀ y, Contact.A Q y x → ¬ Q y u) ∧
      (∀ x y, Contact.Agree Q pe x y → Contact.Agree Q f x y → Contact.Row Q x y) ∧
      (∃ M y, ContactForward Q f M ∧ M f y ∧ Q y pe) := by
  obtain ⟨j,ej⟩ := (rotation (F := Complex)).1.left pe
  exact ⟨symmetric,loop,run,read,quarter,quarter,pf,j,contact_transport rotation.1,
    across,ej,(rotation.1.edge ej ej).mp loop,
    fun _ _ h _ a => rotation.2 _ _ h _ (frame_direction.mp a),separate,forward⟩

/-- Iteration produces a new live row at every depth. -/
theorem growth (n : Nat) :
    let Q := bilinear (F := Complex)
    (∀ x, UnitStage Q pe n x → UnitStage Q pe (Nat.succ n) x) ∧
    ∃ x, Aligned Q pe x ∧ ¬ Origin Q x ∧ UnitStage Q pe (Nat.succ n) x ∧
      ∀ y, UnitStage Q pe n y → ¬ SameRow Q x y :=
  repeat_growth symmetric loop transverse run interchange n

/-- The placement test cannot be restored by changing the auxiliary
    motions or the transverse mark. -/
theorem no_directions : ¬ DirectionTests (bilinear (F := Complex)) pe := by
  intro tests
  obtain ⟨_,_,_,_,⟨_,_,_,_,_,_,_,_,turn⟩,closed⟩ := contact_frame tests
  obtain ⟨i,sq⟩ := squares (-𝟙)
  obtain ⟨x,hit,miss⟩ := isotropic i sq
  have off : ¬ ∀ y, Aligned bilinear (pe : Pt Complex) y :=
    fun all => transverse (fun y => frame_direction.mpr (all y))
  obtain ⟨u,line,contact⟩ := hs_contact_on_line symmetric blank
    (hs_closure_axes blank symmetric closed) off am_unit loop turn hit
  exact miss u line contact

theorem no_solution : ¬ ∃ K L, rax_solution (bilinear (F := Complex)) pe K L :=
  fun ⟨_,_,s⟩ => no_directions (contact_directions s loop)

#print axioms isotropic
#print axioms squares
#print axioms run
#print axioms raw
#print axioms growth
#print axioms no_directions
#print axioms no_solution
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.Split
