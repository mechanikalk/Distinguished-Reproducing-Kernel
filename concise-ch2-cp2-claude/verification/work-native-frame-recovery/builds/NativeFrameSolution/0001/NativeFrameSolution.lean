import NativeFrameResult

/-! Restore the arithmetic and symmetry proofs at every accepted
certificate, then select the two possible orientations and read
the enlarged interpretation directly from a reproduced table. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l m : X}

open Axis
variable {n : Nat} {K : X → X → X → Prop} {S : X → X → Prop}
def FrameLevels (Q : X → X → Prop) (e f i : X) :=
  AllDepths Q e f i (fun _ => FrameReport Q e f i)

def WithFrames (Q : X → X → Prop) (e f i : X) := Attach Q e f i (FrameLevels Q e f i)

theorem frameBook_justified (Q : X → X → Prop) (e f i : X) :
    Justified Q e f i (FrameLevels Q e f i) :=
  (depths_iff.mpr ((criterion Q e f i _).1.mpr (fun h _ => frame_report h))).justified

theorem frameBook_iff (x : X) : WithFrames Q e f i x ↔ Checked Q e f i x :=
  ((frameBook_justified Q e f i).2.2.1 x).trans (checked_iff x).symm

theorem frameBook_original (frame : Axis.Frame Q e f i) {m : Nat} (key : Numeral Q e f m x)
    (lt : m<20) : WithFrames Q e f i x ↔ readings Q e f i m :=
  (frameBook_iff x).trans (checked_original frame key lt)

def FrameEvidence (Q : X → X → Prop) (e f i : X) :=
  FrameReport Q e f i ∧
  (∀ k, Justified Q e f i (Iterate Q e f i (fun _ => FrameReport Q e f i) k)) ∧
  Justified Q e f i (FrameLevels Q e f i)

theorem frameBook_read (key : Numeral Q e f (levels Q e f i n).count x)
    (out : WithFrames Q e f i x) : FrameEvidence Q e f i :=
  ⟨(out.2 n key).read.1,(out.2 n key).read.2,(family_closed.mp (out.2 n key)).2⟩

def FrameRuns (Q : X → X → Prop) (e f i t o a b : X) :=
  let V := WithFrames Q e f i
  Holds Q e f V a ∧ (¬ Hit Q e f b a) ∧
  (∃ r d y k s, Cell Q e f a b r ∧ Cell Q e f r t d ∧
      Manual Q e f d ∧ Models Q e f V d ∧
      Cell Q e f b o y ∧ Cell Q e f k o s ∧ Accept Q e f d a y s ∧ V b) ∧
  FrameEvidence Q e f i

theorem runFrames (frame : Axis.Frame Q e f i) (key : Numeral Q e f (levels Q e f i n).count y)
    (old : CompletedStep Q e f i t o x y) : FrameRuns Q e f i t o x y := by
  obtain ⟨ins,missing,⟨r,d,w,k,s,c,add,m,model,target,script,ok,_⟩,_⟩ := old
  have mdl : Models Q e f (WithFrames Q e f i) d := (frameBook_justified Q e f i).2.2.2.1 d |>.mpr model
  have truth : Holds Q e f (WithFrames Q e f i) x :=
    fun z hit => ((frameBook_justified Q e f i).2.2.1 z).mpr (ins z hit)
  have out := accepted_output frame mdl truth target ok
  exact ⟨truth,missing,⟨r,d,w,k,s,c,add,m,mdl,target,script,ok,out⟩,frameBook_read key out⟩

def SupportedFrames (Q : X → X → Prop) (e f i : X) :=
  let V := WithFrames Q e f i
  Membership Q e f i ∧ ∃ t, Initial Q e f t ∧ Support Q e f t V ∧ (∃ x, V x) ∧
    (∀ o, Origin Q o → ∀ x, V x ↔ Axis.Repairs Q e f t V o x) ∧
    (∀ W, Support Q e f t W → (∃ x, W x) → ∀ x, W x ↔ V x) ∧
    ∃ o, Origin Q o ∧ ∀ n, ∃ a b, Pack Q e f (Before (levels Q e f i n).count) a ∧
      Numeral Q e f (levels Q e f i n).count b ∧ FrameRuns Q e f i t o a b

theorem supported_frames : Three Q e f i ↔ SupportedFrames Q e f i := by
  constructor
  · intro h
    obtain ⟨t,table,g⟩ := (recover h).book
    obtain ⟨mem,sup,⟨x,hx⟩,_,unique,_⟩ := (fold_back table).mp g
    have support := (support_congr (frameBook_iff (Q:=Q) (e:=e) (f:=f) (i:=i)) (t:=t)).mpr sup
    have frame := from_pressure (pressure_iff.mpr h)
    obtain ⟨o,ho,steps⟩ := all_steps table g
    refine ⟨mem,t,table,support,⟨x,(frameBook_iff x).mpr hx⟩,
      (internal frame).recover t table _ support,
      fun W s ex y => (unique W s ex y).trans (frameBook_iff y).symm,o,ho,?_⟩
    intro n
    obtain ⟨a,b,p,key,old⟩ := steps n
    exact ⟨a,b,p,key,runFrames frame key old⟩
  · rintro ⟨_,_,_,_,_,_,_,_,_,all⟩
    obtain ⟨_,_,_,_,_,_,_,ev⟩ := all 0
    exact ev.1.prior.recovered.inputs


def OrientedFrames (K : X → X → X → Prop) (S : X → X → Prop) :=
  let D := Observation.cubic K
  ∃ e f i, D.Candidate e f ∧ S e i ∧ (∀ x, S e x → x=i) ∧
    (∀ x y, S x y ↔ D.phase i x y) ∧ SupportedFrames D.edge e f i

theorem selected_frames (c : Observation.ReproducesKernel K) (S : X → X → Prop) :
    TableSelected K S ↔ OrientedFrames K S := by
  apply (Observation.table_recovery c S).trans
  constructor
  · rintro ⟨e,f,i,a,b,d,g,t⟩
    exact ⟨e,f,i,a,b,d,g,supported_frames.mp (supported_report.mpr t)⟩
  · rintro ⟨e,f,i,a,b,d,g,t⟩
    exact ⟨e,f,i,a,b,d,g,supported_report.mp (supported_frames.mpr t)⟩

theorem return_frames :
    Observation.ReproducesKernel K ↔
      Projective.Rebuilt K ∧ ∃ S, TableSelected K S ∧ OrientedFrames K S ∧
        ∃ e f i, SupportedFrames (KernelEdges K) e f i ∧
          ∀ x y z, K x y z ↔ Projective.kernel (KernelEdges K) e true x y z := by
  constructor
  · intro c
    obtain ⟨e,f,i,b⟩ := Observation.certified_iff.mp c.1
    have h : RealizesKernel (KernelEdges K) e f i K :=
      ⟨b.joint,fun x y z => (c.2 _ _ _).trans ((Observation.decoded_self b).kernel _ x y z)⟩
    have chosen := (h.selected _).mpr (selected_phase h.1)
    exact ⟨Projective.rebuild c,_,chosen,(selected_frames c _).mp chosen,e,f,i,
      supported_frames.mp h.1,fun x y z =>
        (h.2 x y z).trans (Projective.kernel_iff h.1 true x y z).symm⟩
  · rintro ⟨_,_,_,_,e,f,i,s,exactK⟩
    have h := supported_frames.mpr s
    exact Observation.recognize_kernel.mpr ⟨_,e,f,i,h,fun x y z =>
      (exactK _ _ _).trans (Projective.kernel_iff h true x y z)⟩

#print axioms frameBook_original
#print axioms supported_frames
#print axioms selected_frames
#print axioms return_frames
end Concise.NativeIncidenceDiagram.LocalBook.Profile
