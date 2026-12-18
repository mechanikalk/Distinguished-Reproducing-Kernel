import RHFrameDistinction
import RHFrameFaithful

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


/-- For the given mark, replace the transverse branch in the original
    step by preservation of all distinctions under joint evaluation.
    The remaining contact tests stay explicit. -/
theorem frame_readings_iff (unit : FrameUnit Q e) :
    FrameAccess Q e ↔
    let M := FrameShift Q e
    (∀ x y, Q x y → Q y x) ∧
    ∃ o f D, pmx_step Q e o M ∧
      (∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a) ∧
      sx_quiet Q e f ∧ Bridge Q Q D ∧ D f e ∧ wa_axis Q e o D ∧ ws_positive Q e o M ∧
      ∀ x y u v, M x u → M y v → (SameRow Q x y ↔ Same Q e u v ∧ Same Q f u v) := by
  constructor
  · intro acc
    obtain ⟨o,fr⟩ := frame_access_open acc
    have rows := (frame_row_iff fr).mpr ((frame_unit_iff acc).mp unit)
    obtain ⟨sym,m,oe,ax,f,D,q,d,fe,row,step⟩ := fr
    obtain ⟨squares,split,cal⟩ := (frame_local_iff sym m oe q d fe).mp ⟨ax,row,step⟩
    obtain ⟨s,loc,_⟩ := ws_local sym m oe q ax split
    obtain ⟨_,P,w⟩ := rw_fixed.mp (ls_fixed.mpr ⟨sym,m,oe,ax,q,d,fe,row,step,rows⟩)
    exact ⟨sym,o,f,D,s,loc,q,d,fe,squares,cal,frame_faithful w⟩
  rintro ⟨sym,o,f,D,s,loc,q,d,fe,squares,cal,keep⟩
  exact frame_access_iff.mpr ⟨o,_,frame_from_distinctions sym s loc q d fe squares cal
    (fun x y u v xu yv he hf => (keep x y u v xu yv).mpr ⟨he,hf⟩)⟩

/-- From the original statement alone, some mark has exact return
    and the two readings after evaluation distinguish all input rows. -/
theorem frame_readings (h : Concise.ContactInput.datum Q) :
    ∃ e f, FrameUnit Q e ∧ sx_quiet Q e f ∧
      ∀ x y u v, FrameShift Q e x u → FrameShift Q e y v →
        (SameRow Q x y ↔ Same Q e u v ∧ Same Q f u v) := by
  obtain ⟨e,acc,unit⟩ := frame_unit_datum.mpr h
  obtain ⟨_,_,f,_,_,_,q,_,_,_,_,both⟩ := (frame_readings_iff unit).mp acc
  exact ⟨e,f,unit,q,both⟩

#print axioms frame_readings_iff
#print axioms frame_readings
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
