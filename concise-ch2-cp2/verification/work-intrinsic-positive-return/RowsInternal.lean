import RowsDivide
import RowsGraphGram

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.RowField
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open NativeIncidenceDiagram.PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open ClaudeModel ClaudeModel.Fld Rows RowsSpan
local notation "Ax" => {q : X // Radial (Links K) e q}

open RowsGraph EventFrame

/-- The original axis is the field carrier. Its field structure and
    the entire Gram table are built from the same intercept function. -/
theorem rows_internal (r : ReturnsAt K e f o) (D : X → X → Ax → Ax → Ax)
    (cut : ∀ x y t b, Intercept (Links K) e f o x y t.val b.val (D x y t b).val) :
    ∃ (_ : Fld Ax) (G : X → X → Ax),
      (∀ x y, K x y o ↔ G x y= -𝟙) ∧ (∀ x y, (G x y)†=G y x) ∧ RowSpan G ∧
      (∀ a : Ax, G a.val e=a) ∧ Fld.inv (𝟘 : Ax)=𝟘 ∧
      (∀ x y z, Projective.pairing (Links K) e x y z ↔ (G x y).val=z) ∧
      (∀ x y t b, D x y t b=(G x y + -t)*chartInv (b†)) := by
  obtain ⟨p,anc,ab,_⟩ := Release.geometry r
  obtain ⟨F,hz,he,sa,sm,sj,iz⟩ := rows_assemble p anc ab D cut
  letI : Fld Ax := F
  let S := fun (x : X) (a : Ax) => a.val=x
  have s : rows_graph_axis (Links K) e f S := rows_field_graph p F sa sm sj
  let G := fun x y => D x y 𝟘 𝟙
  have pair (x y : X) : Projective.pairing (Links K) e x y (G x y).val := by
    have test := cut x y 𝟘 𝟙
    rw [hz,he] at test
    exact (rows_cut_pair p).mp test
  have read (x y z : X) : Projective.pairing (Links K) e x y z ↔ S z (G x y) :=
    ⟨fun h => pair_unique p (pair x y) h,fun h => (show (G x y).val=z from h) ▸ pair x y⟩
  have link (x y : X) : K x y o ↔ G x y= -𝟙 := by
    refine (RayCycle.compact_link r).trans ((pair_hit p (pair x y)).trans
      ((anchor_edge p.incidence p.moves anc (G x y).property).trans ?_))
    have sum := sa 𝟙 (G x y)
    rw [he] at sum
    constructor
    · rintro ⟨z,oz,t⟩
      obtain rfl := p.pin oz
      exact neg_unique (Subtype.ext (((Seed.moves p.incidence p.moves).single p.origin sum t).trans hz.symm))
    intro eq
    have eqz : Fld.add 𝟙 (G x y) = 𝟘 := eq.symm ▸ addN (𝟙 : Ax)
    rw [eqz,hz] at sum
    exact ⟨o,p.origin,sum⟩
  have her (x y : X) : (G x y)†=G y x :=
    Subtype.ext (adjoint_unique p (sj _) (pair_hermitian p (pair x y) (pair y x)))
  have span : RowSpan G := by
    intro x y a b
    obtain ⟨w,all⟩ := rows_span_total r a.property b.property x y
    refine ⟨w,?_⟩
    intro z
    exact Subtype.ext ((read w z _).mp ((all z _).mpr
      ⟨_,_,_,_,pair x z,pair y z,sm a _,sm b _,sa _ _⟩))
  refine ⟨F,G,link,her,span,fun a => Subtype.ext ((read _ _ _).mp (p.unit_pair a.property)),
    iz,read,?_⟩
  intro x y t b
  exact Subtype.ext ((rows_divide p s (pair x y) (show S _ (G x y) from rfl)
    (show S _ t from rfl) (show S _ b from rfl)).mp (cut x y t b)).symm

/-- Conversely a normalized presentation on the native axis already
    computes those intercepts. No choice of representatives is needed. -/
theorem rows_internal_iff (r : ReturnsAt K e f o) :
    (∃ D : X → X → Ax → Ax → Ax,
      ∀ x y t b, Intercept (Links K) e f o x y t.val b.val (D x y t b).val) ↔
    ∃ (_ : Fld Ax) (G : X → X → Ax),
      (∀ x y, K x y o ↔ G x y= -𝟙) ∧ (∀ x y, (G x y)†=G y x) ∧ RowSpan G ∧
      (∀ a : Ax, G a.val e=a) := by
  constructor
  · rintro ⟨D,cut⟩
    obtain ⟨F,G,link,her,span,id,_⟩ := rows_internal r D cut
    exact ⟨F,G,link,her,span,id⟩
  rintro ⟨F,G,link,her,span,id⟩
  letI : Fld Ax := F
  let S := fun x a => (G x e,G x f)=(a,𝟘)
  obtain ⟨s,read⟩ := rows_graph_from_gram r link her span
  have code (a : Ax) : S a.val a :=
    pair_eq (id a) (((axis_code r link her span).2.1 _).mp a.property)
  refine ⟨fun x y t b => (G x y + -t)*chartInv (b†),?_⟩
  intro x y t b
  obtain ⟨_,_,pair,_⟩ := pair_value r.spine x y
  exact (rows_divide r.spine s pair ((read _ _ _).mp pair) (code t) (code b)).mpr (code _)

#print axioms rows_internal
#print axioms rows_internal_iff
end Concise.FieldModel.RowField
