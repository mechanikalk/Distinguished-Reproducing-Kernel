import NativeFactorsRead

/-! Compare the entire factor table to the projective form. A return of the origin label in the pivot column recovers contact with the additive opposite. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

variable (p : Spine Q e f o)
include p

theorem drawn_form (x y z : X) :
    DrawFactor Q e f o x y z ↔ Projective.form Q e true x y z := by
  constructor
  · rintro ⟨a,_,_,r,m,me,mz⟩
    have rz := (p.low _).mpr (link ((p.low _).mp r.1) (m.stays mz))
    exact ⟨_,(read_pair p _ _ _).mp r,(shift_add p _ _ _).mp
      ⟨.inl rfl,r.1,rz,_,m,me,mz⟩⟩
  rintro ⟨a,r,t⟩
  obtain ⟨_,_,_,_,m,me,mz⟩ := (shift_add p _ _ _).mpr t
  exact ⟨_,_,(spine_image p _).mpr r.1,(read_pair p _ _ _).mpr r,m,me,mz⟩

theorem drawn_rows (a : Anchor Q e) : Agree (DrawFactor Q e f o) (RowFactor Q e f o) :=
  fun _ _ _ => (drawn_form p _ _ _).trans (row_factor p a _ _ _).symm

theorem drawn_at_pivot (rx : Radial Q e x) :
    DrawFactor Q e f o x e z ↔ Plus Q e f e x z := by
  refine (drawn_form p x e z).trans ⟨?_,p.unit_form⟩
  rintro ⟨_,t,v⟩
  obtain rfl := pair_unique p t (p.unit_pair rx)
  exact (p.incidence.projective_plus p.moves _ _ _).mp v

theorem column_anchor (h : ColumnTest Q e f o) : Anchor Q e := by
  have m := Seed.moves p.incidence p.moves
  obtain ⟨a,s⟩ := m.solve p.origin (.inl rfl) (zero_axis p.origin)
  have v := (p.incidence.projective_plus p.moves _ _ _).mpr (m.commute p.origin s)
  exact ⟨o,_,p.origin,v.1,v.2.2.2,h.2.2.2 _ ((drawn_at_pivot p v.1).mpr s)⟩

theorem column_test (a : Anchor Q e) : ColumnTest Q e f o := by
  have m := Seed.moves p.incidence p.moves
  refine ⟨?_,?_,?_,fun _ k => (contact_level p a ((drawn_form p _ _ _).mp k)).mpr rfl⟩
  · intro x
    obtain ⟨_,_,h,_⟩ := form_value p true x e
    exact ⟨_,(drawn_form p _ _ _).mpr h⟩
  · intro z rz
    obtain ⟨x,s⟩ := m.solve p.origin (.inl rfl) rz
    have rx := ((p.incidence.projective_plus p.moves _ _ _).mpr s).2.1
    exact ⟨x,(drawn_at_pivot p rx).mpr s⟩
  intro x y z fx fy l r
  exact m.cancel p.origin ((drawn_at_pivot p ((p.low x).mpr fx)).mp l)
    ((drawn_at_pivot p ((p.low y).mpr fy)).mp r)

#print axioms drawn_form
#print axioms drawn_rows
#print axioms drawn_at_pivot
#print axioms column_anchor
#print axioms column_test
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
