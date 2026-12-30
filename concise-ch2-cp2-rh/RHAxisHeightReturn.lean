import RHAxisHeight

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q : X → X → Prop} {e : X} {K L : X → X → X → Prop}

/-- On separated compact rows the partner can be recomputed from K.
    The original contacts are still recognized in one of the two faces. -/
theorem height_partner (s : rax_solution Q e K L) (pin : DistinctAxis Q e)
    (thin : Direction.Thin (Links K)) :
    hs_ongoing (Links K) e K (hs_mate K) ∧
      (Equivalent Q (Links K) ∨ Equivalent Q (Links (hs_mate K))) := by
  have pair : rax_solution Q e K (hs_mate K) :=
    hs_replace_tables s (fun _ _ _ => Iff.rfl) (hs_mates s).1
  obtain ⟨t,d,_⟩ := hs_exact_decode pair pin (Links K) (.inl (fun _ _ => Iff.rfl))
  exact ⟨hs_course_continue t d thin,(hs_input_faces pair).mp pair⟩

/-- Occupied rows of the input carry one table. The stored statement
    specifies how the rows are read and tests the table on its own contacts.
    Distinct names away from the axis may represent the same row. -/
def HeightPresentation (Q : X → X → Prop) : Prop :=
  ∃ (e : X) (Y : Type) (W : Y → Y → Prop) (F : X → Y → Prop) (i : Y) (U : Y → Y → Y → Prop),
    Bridge Q W F ∧ F e i ∧ (∀ a b, SameRow W a b → a=b) ∧
    (∀ x y a, Radial Q e x → F x a → F y a → y=x) ∧
    hs_member U (hs_mate U)
      ((Equivalent W (Links U) ∨ Equivalent W (Links (hs_mate U))) ∧ AxisHeight U i)

theorem height_presentation_from_datum (h : Concise.ContactInput.datum Q) :
    HeightPresentation Q := by
  obtain ⟨e,K,L,s,pin⟩ := hs_exact_criterion.mp h
  obtain ⟨Y,W,F,i,U,V,d,di,sep,_,_,t⟩ := hs_occupied s pin
  have pp : DistinctAxis W i := fun {_ _} _ r => sep _ _ r
  obtain ⟨cont,face⟩ := height_partner t pp (hs_compact_thin t sep)
  refine ⟨e,Y,W,F,i,U,d,di,sep,?_,axis_height_record.mpr ⟨face,cont⟩⟩
  exact fun _ _ _ rx xa ya => pin rx ((hs_row_names d sep ya xa).mpr rfl)

/-- Decode the stored test before appealing to a solution. Pull back
    the resulting frame and separate the original axial names. -/
theorem height_presentation_recover (p : HeightPresentation Q) :
    Concise.ContactInput.datum Q := by
  obtain ⟨e,Y,W,F,i,U,d,di,sep,ax,stored⟩ := p
  obtain ⟨face,cont⟩ := axis_height_record.mp stored
  have sol := (hs_shared_recover (hs_ongoing_iff.mp cont).1).1
  have atW : rax_solution W i U (hs_mate U) := (hs_input_faces sol).mpr face
  obtain ⟨a,b,_,_,_,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp atW)
  obtain ⟨o,ho⟩ := d.right a
  obtain ⟨f,hf⟩ := d.right b
  refine op_prior.mp (rw_comparison.mpr ⟨e,⟨o,f,_,_,_,rw_across d.flip di ho hf w⟩,?_⟩)
  intro x y rx row
  obtain ⟨u,xu⟩ := d.left x
  obtain ⟨v,yv⟩ := d.left y
  have eq := (hs_row_names d sep yv xu).mp row
  exact ax x y u rx xu (eq ▸ yv)

theorem height_presentation_iff :
    Concise.ContactInput.datum Q ↔ HeightPresentation Q :=
  ⟨height_presentation_from_datum,height_presentation_recover⟩

/-- The original pair also records the input, the one-table presentation
    and the two implications connecting them. -/
theorem height_presentation_closure (h : Concise.ContactInput.datum Q) :
    ∃ e K L, hs_shared Q e K L ∧ hs_member K L
      (Concise.ContactInput.datum Q ∧ HeightPresentation Q ∧
        (Concise.ContactInput.datum Q ↔ HeightPresentation Q)) := by
  obtain ⟨e,K,L,s,pin⟩ := hs_exact_criterion.mp h
  exact ⟨e,K,L,hs_at_pair s pin,(hs_member_rule s _).mp
    ⟨h,height_presentation_from_datum h,height_presentation_iff⟩⟩

/-- A closed witness has the compact contacts as its input. Its own
    table and computed partner record the equivalence and the test. -/
theorem axis_height_model :
    ∃ (X : Type) (K : X → X → X → Prop) (e : X),
      Concise.ContactInput.datum (Links K) ∧ AxisHeight K e ∧
      hs_ongoing (Links K) e K (hs_mate K) ∧ hs_member K (hs_mate K)
        ((Concise.ContactInput.datum (Links K) ↔ HeightPresentation (Links K)) ∧ AxisHeight K e) := by
  obtain ⟨X,Q,e,K,L,_,cont,_⟩ := hs_response_exists
  obtain ⟨shared,thin⟩ := hs_ongoing_iff.mp cont
  obtain ⟨s,pin⟩ := hs_shared_recover shared
  have live := (height_partner s pin thin).1
  obtain ⟨t,pp⟩ := hs_shared_recover (hs_ongoing_iff.mp live).1
  have datum := hs_exact_criterion.mpr ⟨e,K,hs_mate K,t,pp⟩
  exact ⟨X,K,e,datum,axis_height_single.mpr live,live,axis_height_record.mpr
    ⟨height_presentation_iff,live⟩⟩

#print axioms height_partner
#print axioms HeightPresentation
#print axioms height_presentation_from_datum
#print axioms height_presentation_recover
#print axioms height_presentation_iff
#print axioms height_presentation_closure
#print axioms axis_height_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
