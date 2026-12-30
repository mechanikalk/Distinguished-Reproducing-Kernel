import RHFrameOrigin
import RHFrameProbe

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


/-- Test the contact structure at one mark. Neither an origin, a choice
    of displacement nor any universal equality of readings is supplied. -/
def FrameAccess (Q : X → X → Prop) (e : X) :=
  let M := FrameShift Q e
  (∀ x y, Q x y → Q y x) ∧ pmx_map Q M ∧
  ∃ f D, sx_quiet Q e f ∧ Bridge Q Q D ∧ D f e ∧ DistinctAxis Q e ∧
    (∀ a, Radial Q e a → (∀ v, M v e → v=a) ∨ ∃ H, wa_square Q e a D H) ∧
    ws_step Q e f M ∧
    ∃ k v H J, M k v ∧ M v e ∧ pmv_pair Q H J ∧ Chain H Q e e ∧ Chain H Q k k

theorem frame_access_open (acc : FrameAccess Q e) :
    ∃ o, sgl_frame Q e o (FrameShift Q e) := by
  obtain ⟨sym,m,f,D,quiet,d,fe,sep,ax,step,k,v,H,J,kv,ve,p,ee,kk⟩ := acc
  have axis : wa_axis Q e v D :=
    ⟨sep,fun a ha => (ax a ha).imp (fun rule => (rule v ve).symm) id⟩
  obtain ⟨h,row,s⟩ := (frame_local_iff sym m ve quiet d fe).mpr
    ⟨axis,step,k,H,J,kv,p,ee,kk⟩
  exact ⟨v,sym,m,ve,h,f,D,quiet,d,fe,row,s⟩

theorem frame_access_iff : FrameAccess Q e ↔ ∃ o M, sgl_frame Q e o M := by
  constructor
  · intro acc
    obtain ⟨o,fr⟩ := frame_access_open acc
    exact ⟨o,_,fr⟩
  rintro ⟨o,M,fr⟩
  have canon := frame_shift fr
  obtain ⟨sym,m,oe,axis,f,D,quiet,d,fe,row,s⟩ := canon
  obtain ⟨⟨sep,ax⟩,step,k,H,J,ko,p,ee,kk⟩ :=
    (frame_local_iff sym m oe quiet d fe).mp ⟨axis,row,s⟩
  exact ⟨sym,m,f,D,quiet,d,fe,sep,fun a ha =>
    (ax a ha).imp (fun eq v ve => ((frame_origin_shift fr v).mp ve).trans eq.symm) id,
    step,k,o,H,J,ko,oe,p,ee,kk⟩

/-- Both tests concern the same mark and the same contact relation. -/
def FrameSeed (Q : X → X → Prop) := ∃ e, FrameAccess Q e ∧ FrameProbe Q e

theorem frame_seed_iff : FrameSeed Q ↔ Concise.ContactInput.datum Q := by
  constructor
  · rintro ⟨e,acc,check⟩
    obtain ⟨o,fr⟩ := frame_access_open acc
    exact sgl_literal.mpr ⟨e,o,_,fr,(frame_row_iff fr).mpr check⟩
  intro h
  obtain ⟨e,o,M,fr,row⟩ := sgl_literal.mp h
  exact ⟨e,frame_access_iff.mpr ⟨o,M,fr⟩,(frame_row_iff fr).mp row⟩

#print axioms FrameAccess
#print axioms frame_access_open
#print axioms frame_access_iff
#print axioms FrameSeed
#print axioms frame_seed_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
