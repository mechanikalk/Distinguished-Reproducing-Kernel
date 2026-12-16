import ReturnContactLabEntries
import ReturnContactLabField

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace Concise.TransverseLab.Three
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Joint Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same)
open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open EdgeTest Positive ScriptSign ReversalAxis

variable {F : Type} [Skew F]



theorem nonstationary (x y : Pt F) (xy : act shift x y) : ¬ SameRow Q x y := by
  intro same
  obtain rfl := row_eq same
  have eq : x.1+𝟭=x.1 := congrArg Prod.fst (show shift x=x from xy)
  exact Skew.one_ne_zero (add_cancel (eq.trans (add0 _).symm))

theorem no_input : ¬ ent_datum (Q (F:=F)) := by
  rintro ⟨_,_,_,h,_⟩
  exact no_base (ent_marked.mp h).1

theorem no_solution (x : Pt F) (K L : Pt F → Pt F → Pt F → Prop) :
    ¬ rf_solution Q x K L :=
  fun ok => no_input (ent_equation.mp ok).1.1

open Concise.FieldModel.Euclid

/-- Complex dimension three satisfies all entry-frame requirements
except the common turn condition. Even the full paired action preserves
every directed reading. No choice of marks gives an entry frame. -/
theorem counterexample :
    ∃ (X : Type) (R : X → X → Prop) (e o f : X) (M D : X → X → Prop),
      (∀ x y, R x y → R y x) ∧ pmx_step R e o M ∧
      sx_quiet R e f ∧ pmv_turn R D f e ∧
      (∀ a, Radial R e a → a=o ∨ ∃ H J, pmv_pair R H J ∧
        (∃ x y u v, D x u ∧ D y v ∧ Chain H R x y ∧ ent_same R x y u v) ∧
        ∀ z, (∀ u v, Chain H R e u → J u v → R z v) → z=a) ∧
      (∀ x, ∃ a V, pmv_turn R V x a ∧ Radial R e a) ∧
      (∃ t, ¬ ent_same R e t t e) ∧ (∃ G, pmv_pair R G G ∧ Chain G R e e) ∧
      (∀ A B, pmv_pair R A B → ∀ x y u v, A x u → B y v → ent_same R x y u v) ∧
      (∀ x y, M x y → ¬ SameRow R x y) ∧
      (∀ i j, ¬ Origin R i → ¬ Origin R j →
        ∃ z, sx_quiet R i z ∧ sx_quiet R j z ∧ ¬ Origin R z) ∧
      (∀ i j N, ¬ ent_frame R i j N) ∧ ¬ ent_datum R ∧
      ∀ i K L, ¬ rf_solution R i K L := by
  refine ⟨Pt Complex,Q,pe,po,pf,act shift,act flip,sym,
    ⟨pmx_of translated.1,translated.2⟩,transverse,
    pmv_turn_of swap_action rfl,target,to_mark,directed ThreeField.three_phase,diagonal,
    ?_,nonstationary,hidden,?_,no_input,no_solution⟩
  · exact fun _ _ p _ _ _ _ xu yv => exact_return ThreeField.three_comm p xu yv
  exact fun _ _ _ frame => no_base (ent_marked.mp frame).1

#print axioms nonstationary
#print axioms no_input
#print axioms no_solution
#print axioms counterexample
end Concise.TransverseLab.Three

