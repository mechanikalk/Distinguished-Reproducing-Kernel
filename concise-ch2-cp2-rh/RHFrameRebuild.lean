import RHFrameUnit
import RHFrameHistoryLink

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool} {A B C E F G U V W Z : X × X}
variable {R S : (X × X) → (X × X) → Prop} {T : X → X → Prop}


/-- One successful old-style reconstruction at any cell supplies
    the full marked data at the very same unit. -/
theorem frame_rebuild_open (d : Equivalent Q (Links K)) (unit : hs_unit K e)
    (pin : DistinctAxis Q e) (hit : hs_rebuild K x y z) :
    FrameAccess Q e ∧ FrameUnit Q e := by
  obtain ⟨i,o,f,M,D,P,_,coherent,w,_⟩ := hit
  have row := coherent e unit
  have eq : i=e := pin (.inl rfl)
    (fun z => (d i z).trans ((row z).trans (d e z).symm))
  subst i
  obtain ⟨sym,m,oe,ax,quiet,b,fe,r,s,all⟩ := ls_fixed.mp
    (rw_fixed.mpr ⟨pin,P,au_marked d.reverse w⟩)
  have fr : sgl_frame Q e o M := ⟨sym,m,oe,ax,f,D,quiet,b,fe,r,s⟩
  have access := frame_access_iff.mpr ⟨o,M,fr⟩
  exact ⟨access,(frame_unit_iff access).mpr ((frame_row_iff fr).mp all)⟩

/-- Conversely the contact tests suffice for the first successful
    reconstruction in a table with the right contacts and unit names.
    No other entry of K is presumed to equal its reconstruction. -/
theorem frame_rebuild_hit (d : Equivalent Q (Links K)) (unit : hs_unit K e)
    (coherent : ∀ i, hs_unit K i → SameRow (Links K) e i)
    (acc : FrameAccess Q e) (ret : FrameUnit Q e) :
    ∃ a, hs_rebuild K a a e := by
  obtain ⟨o,fr⟩ := frame_access_open acc
  obtain ⟨_,f,D,P,w⟩ := frame_history_mark fr ((frame_unit_iff acc).mp ret)
  have sol := hs_lengths_solution (au_marked d w)
  have select := hs_rebuild_select sol unit coherent
  rcases (hs_input_faces sol).mp sol with first|second
  · obtain ⟨a,row⟩ := (hs_common_unit sol).1.mpr (show SameRow (Links K) e e from am_refl)
    exact ⟨a,(select.1 first a a e).mpr (row a)⟩
  obtain ⟨a,row⟩ := (hs_common_unit sol).2.mpr (show SameRow (Links K) e e from am_refl)
  exact ⟨a,(select.2 second a a e).mpr (row a)⟩

theorem frame_rebuild_iff (d : Equivalent Q (Links K)) (unit : hs_unit K e)
    (coherent : ∀ i, hs_unit K i → SameRow (Links K) e i)
    (pin : DistinctAxis Q e) (ret : FrameUnit Q e) :
    (∃ x y z, hs_rebuild K x y z) ↔ FrameAccess Q e := by
  refine ⟨fun ⟨_,_,_,hit⟩ => (frame_rebuild_open d unit pin hit).1,?_⟩
  intro acc
  obtain ⟨a,h⟩ := frame_rebuild_hit d unit coherent acc ret
  exact ⟨a,a,e,h⟩

#print axioms frame_rebuild_open
#print axioms frame_rebuild_hit
#print axioms frame_rebuild_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
