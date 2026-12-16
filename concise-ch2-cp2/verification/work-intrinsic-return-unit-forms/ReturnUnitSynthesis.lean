import ReturnUnitDual
import ReturnUnitSelected
import ReturnUnitSpread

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
variable {s n g : X}

variable {A B : X → X → X → X → Prop} {r q : X}

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}

variable {Z : Type} {P : Z → Z → Prop} {i' j' o' : Z}
variable {G : X → Z → Prop} {H : Y → Z → Prop}


variable {W : X → Y → Prop} {z₁ z₂ u₁ v₁ w₁ x₁ y₁ r₁ : X}
variable {z₁' z₂' u₁' v₁' w₁' x₁' y₁' r₁' j'₁ : Y}
/-- One witness ties the same original tables to the two central actions,
    the two homogeneous forms, and their measurement domains. -/
theorem mg_from_input (h : Concise.ContactInput.datum Q) :
    ∃ (e o : X) (K L : X → X → X → Prop)
      (Y : Type) (R : Y → Y → Prop) (G : X → Y → Prop) (E F O : Y)
      (l r : mg_side R E F),
      mg_center_law Q o ∧ rf_solution Q e K L ∧ rf_solution (mg_other Q) e K L ∧
      (Bridge Q R G ∨ Bridge Q (po_flip R O) G) ∧ G e E ∧ G o O ∧
      Start R E F O ∧ cor_roots R E F ∧
      l.val=E ∧ Plus R E F E r.val O ∧ l ≠ r ∧ (∀ i : mg_side R E F, i=l ∨ i=r) ∧
      (∀ H, mg_center R H → ∃ i : mg_side R E F,
        Agree (mg_response_form R E F H) (mg_affine R E F i) ∧
        ∀ j, Agree (mg_response_form R E F H) (mg_affine R E F j) → j=i) ∧
      Agree (mg_response_form R E F Eq) (mg_affine R E F l) ∧
      Agree (mg_response_form R E F (mg_opposite R)) (mg_affine R E F r) ∧
      ¬ Agree (mg_affine R E F l) (mg_affine R E F r) ∧
      ir_carry G K (fun x y z => ∃ a b, mg_affine R E F l x y a ∧
        Times R E F a a b ∧ Times R E F a b z) ∧
      ir_carry G L (fun x y z => ∃ a b c, mg_affine R E F r x y a ∧ Times R E F a a b ∧
        Times R E F a b c ∧ NativeIncidencePlane.Reciprocal R E F c z) ∧
      (∀ i x y a b c d q t, Grid R E F a b x → Grid R E F c d y →
        (mg_measure R E F i x y q t ↔ mg_read R E F O i (E,a,b) (E,c,d) q t)) ∧
      (∀ A B, hg_vector R E A → hg_vector R E B →
        ((A≠(O,O,O) ∧ B≠(O,O,O)) ↔ ∃ q t, mg_read R E F O l A B q t)) ∧
      (∀ x n, Projective.pairing R E x x n →
        (n=E ↔ ¬ ∃ q t, mg_measure R E F r x O q t) ∧
        (NormLess R E n E ↔ ∃ q t, mg_measure R E F r x O q t ∧ SquareValue R E F t)) ∧
      (∀ i x y n m q t, Projective.pairing R E x x n → Projective.pairing R E y y m →
        mg_measure R E F i x O q t → mg_measure R E F i y O q t → n=m) ∧
      (∀ i j x n q t, Projective.pairing R E x x n → ¬ Origin R n →
        mg_measure R E F i x O q t → mg_measure R E F j x O q t → i=j) := by
  obtain ⟨e,o,_,fr,_⟩ := sgl_literal.mp h
  obtain ⟨K,L,Y,R,G,E,F,O,sol,st,root,de,dz,_,bridge,exactA,every⟩ := pure_marked h fr
  obtain ⟨l,r,one,neg,ne,both,_,a,b,d,all⟩ := mg_selected st root
  obtain ⟨k,p⟩ := every _ exactA
  refine ⟨e,o,K,L,Y,R,G,E,F,O,l,r,(mg_law_on_names h fr).1,sol,(mg_dual sol).1,
    bridge,de,dz,st,root,one,neg,ne,both,all,a,b,d,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun x y z => (k x y z).trans (mg_first st one)
  · exact fun x y z => (p x y z).trans (mg_second st neg)
  · exact fun _ _ _ _ _ _ _ _ _ g i => mg_metric st g i
  · exact fun _ _ g i => mg_cone_domain st one g i
  · exact fun _ _ xx => ⟨mg_sphere st neg xx,mg_ball st neg xx⟩
  · exact fun _ _ _ _ _ _ _ i j => mg_recover st i j
  exact fun _ _ _ _ _ _ i j => mg_separate st i j

#print axioms mg_from_input
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
