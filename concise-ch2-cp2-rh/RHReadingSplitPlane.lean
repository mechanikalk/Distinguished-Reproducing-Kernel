import RHContactDirections

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.Split
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
open Concise.ClaudeModel Concise.ClaudeModel.Fld

variable {F : Type} [Fld F] {k x y : Pt F}

/-- Use the two coordinates of the constructed plane bilinearly.
    The field retains its original involution and its original laws. -/
def bilinear (x y : Pt F) : Prop := x.1 * y.1 + x.2 * y.2 = 𝟙

/-- Compared with the original contact table this permutes the columns. -/
noncomputable def reflection (y : Pt F) : Pt F := (-(y.1†), -(y.2†))

theorem symmetric (x y : Pt F) : bilinear x y → bilinear y x := by
  have eq : y.1 * x.1 + y.2 * x.2 = x.1 * y.1 + x.2 * y.2 := by fring
  exact fun hit => eq.trans hit

theorem column : bilinear x y ↔ ClaudeModel.Q x (reflection y) := by
  have eq : h x (reflection y) = -(x.1 * y.1 + x.2 * y.2) := by fring [h,reflection]
  exact ⟨fun hit => eq.trans (congrArg Neg.neg hit),fun hit => neg_inj (eq.symm.trans hit)⟩

theorem uncolumn : bilinear x (reflection y) ↔ ClaudeModel.Q x y := by
  have back : reflection (reflection y) = y :=
    pair_eq (by fring [reflection]) (by fring [reflection])
  apply Iff.trans column
  rw [back]

theorem row : bilinear x y ↔ ClaudeModel.Q (reflection x) y :=
  ⟨fun hit => Q_symm (column.mp (symmetric _ _ hit)),
    fun hit => symmetric _ _ (column.mpr (Q_symm hit))⟩

theorem origin : Origin bilinear x ↔ x = po :=
  ⟨fun z => origin_iff'.mp (fun _ q => z _ (uncolumn.mpr q)),
    fun eq _ q => (origin_iff'.mpr eq) _ (column.mp q)⟩

theorem blank : Origin bilinear (po : Pt F) := origin.mpr rfl

theorem loop : bilinear (pe : Pt F) pe := by
  unfold bilinear
  fring [pe]

theorem injective (r : SameRow bilinear x y) : x = y :=
  row_inj (fun t => uncolumn.symm.trans ((r (reflection t)).trans uncolumn))

theorem radial : Radial bilinear k x ↔ Radial ClaudeModel.Q k x := by
  constructor
  · rintro (eq|apart)
    · exact .inl eq
    exact .inr (fun ⟨t,kt,xt⟩ => apart ⟨_,uncolumn.mpr kt,uncolumn.mpr xt⟩)
  rintro (eq|apart)
  · exact .inl eq
  exact .inr (fun ⟨t,kt,xt⟩ => apart ⟨_,column.mp kt,column.mp xt⟩)

theorem aligned : Aligned bilinear k x ↔ Radial ClaudeModel.Q k x := by
  constructor
  · rintro ⟨a,ka,r⟩
    exact injective r ▸ radial.mp ka
  exact fun a => rw_align (radial.mpr a)

theorem agreement (nk : k ≠ po) :
    Same bilinear k x y ↔ h (reflection x) k = h (reflection y) k := by
  apply Iff.trans _ (same_iff' nk)
  exact ⟨fun r t kt => row.symm.trans ((r t (radial.mpr kt)).trans row),
    fun r t kt => row.trans ((r t (radial.mp kt)).trans row.symm)⟩

theorem reflected_eq {a b : F} : -(a†) = -(b†) ↔ a = b := by
  constructor
  · intro eq
    exact (cjJ a).symm.trans ((congrArg Fld.conj (neg_inj eq)).trans (cjJ b))
  rintro rfl
  rfl

theorem first : Contact.Agree bilinear pe x y ↔ x.1 = y.1 := by
  apply Iff.trans ((frame_directional symmetric).trans (agreement pe_ne))
  rw [h_pe,h_pe]
  exact reflected_eq

theorem second : Contact.Agree bilinear pf x y ↔ x.2 = y.2 := by
  apply Iff.trans ((frame_directional symmetric).trans (agreement pf_ne))
  rw [h_pf,h_pf]
  exact reflected_eq

theorem read (x : Pt F) : ∃ a, Contact.A bilinear pe a ∧ Contact.Agree bilinear pe x a :=
  ⟨(x.1,𝟘),frame_direction.mpr (aligned.mpr
    ((FieldModel.model_axis_iff _).mpr ⟨_,rfl⟩)),first.mpr rfl⟩

theorem separate (x y : Pt F) (p : Contact.Agree bilinear pe x y)
    (q : Contact.Agree bilinear pf x y) : Contact.Row bilinear x y := by
  have eq : x = y := pair_eq (first.mp p) (second.mp q)
  cases eq
  exact fun _ => Iff.rfl

#print axioms bilinear
#print axioms reflection
#print axioms symmetric
#print axioms column
#print axioms uncolumn
#print axioms row
#print axioms origin
#print axioms blank
#print axioms loop
#print axioms injective
#print axioms radial
#print axioms aligned
#print axioms agreement
#print axioms reflected_eq
#print axioms first
#print axioms second
#print axioms read
#print axioms separate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.Split
