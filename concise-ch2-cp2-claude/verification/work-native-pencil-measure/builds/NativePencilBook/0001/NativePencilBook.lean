import NativePencilReport

/-! Carry the complete return report at every accepted level and recover the earlier solution predicate. -/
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
def PencilLevels (Q : X → X → Prop) (e f i : X) :=
  AllDepths Q e f i (fun _ => PencilReport Q e f i)

def WithPencil (Q : X → X → Prop) (e f i : X) := Attach Q e f i (PencilLevels Q e f i)

theorem pencilBook_justified (Q : X → X → Prop) (e f i : X) :
    Justified Q e f i (PencilLevels Q e f i) :=
  (depths_iff.mpr ((criterion Q e f i _).1.mpr (fun h _ => pencil_report h))).justified

theorem pencilBook_iff (x : X) : WithPencil Q e f i x ↔ Checked Q e f i x :=
  ((pencilBook_justified Q e f i).2.2.1 x).trans (checked_iff x).symm

theorem pencilBook_original (frame : Axis.Frame Q e f i) {m : Nat} (key : Numeral Q e f m x)
    (lt : m<20) : WithPencil Q e f i x ↔ readings Q e f i m :=
  (pencilBook_iff x).trans (checked_original frame key lt)

def PencilEvidence (Q : X → X → Prop) (e f i : X) :=
  PencilReport Q e f i ∧
  (∀ k, Justified Q e f i (Iterate Q e f i (fun _ => PencilReport Q e f i) k)) ∧
  Justified Q e f i (PencilLevels Q e f i)

theorem pencilBook_read (key : Numeral Q e f (levels Q e f i n).count x)
    (out : WithPencil Q e f i x) : PencilEvidence Q e f i :=
  ⟨(out.2 n key).read.1,(out.2 n key).read.2,(family_closed.mp (out.2 n key)).2⟩

def PencilRuns (Q : X → X → Prop) (e f i t o a b : X) :=
  let V := WithPencil Q e f i
  Holds Q e f V a ∧ (¬ Hit Q e f b a) ∧
  (∃ r d y k s, Cell Q e f a b r ∧ Cell Q e f r t d ∧
      Manual Q e f d ∧ Models Q e f V d ∧
      Cell Q e f b o y ∧ Cell Q e f k o s ∧ Accept Q e f d a y s ∧ V b) ∧
  PencilEvidence Q e f i

theorem runPencil (frame : Axis.Frame Q e f i) (key : Numeral Q e f (levels Q e f i n).count y)
    (old : CompletedStep Q e f i t o x y) : PencilRuns Q e f i t o x y := by
  obtain ⟨ins,missing,⟨r,d,w,k,s,c,add,m,model,target,script,ok,_⟩,_⟩ := old
  have mdl : Models Q e f (WithPencil Q e f i) d := (pencilBook_justified Q e f i).2.2.2.1 d |>.mpr model
  have truth : Holds Q e f (WithPencil Q e f i) x :=
    fun z hit => ((pencilBook_justified Q e f i).2.2.1 z).mpr (ins z hit)
  have out := accepted_output frame mdl truth target ok
  exact ⟨truth,missing,⟨r,d,w,k,s,c,add,m,mdl,target,script,ok,out⟩,pencilBook_read key out⟩

def SupportedPencil (Q : X → X → Prop) (e f i : X) :=
  let V := WithPencil Q e f i
  Membership Q e f i ∧ ∃ t, Initial Q e f t ∧ Support Q e f t V ∧ (∃ x, V x) ∧
    (∀ o, Origin Q o → ∀ x, V x ↔ Axis.Repairs Q e f t V o x) ∧
    (∀ W, Support Q e f t W → (∃ x, W x) → ∀ x, W x ↔ V x) ∧
    ∃ o, Origin Q o ∧ ∀ n, ∃ a b, Pack Q e f (Before (levels Q e f i n).count) a ∧
      Numeral Q e f (levels Q e f i n).count b ∧ PencilRuns Q e f i t o a b

theorem supported_pencil : Three Q e f i ↔ SupportedPencil Q e f i := by
  constructor
  · intro h
    obtain ⟨t,table,g⟩ := (recover h).book
    obtain ⟨mem,sup,⟨x,hx⟩,_,unique,_⟩ := (fold_back table).mp g
    have support := (support_congr (pencilBook_iff (Q:=Q) (e:=e) (f:=f) (i:=i)) (t:=t)).mpr sup
    have frame := from_pressure (pressure_iff.mpr h)
    obtain ⟨o,ho,steps⟩ := all_steps table g
    refine ⟨mem,t,table,support,⟨x,(pencilBook_iff x).mpr hx⟩,
      (internal frame).recover t table _ support,
      fun W s ex y => (unique W s ex y).trans (pencilBook_iff y).symm,o,ho,?_⟩
    intro n
    obtain ⟨a,b,p,key,old⟩ := steps n
    exact ⟨a,b,p,key,runPencil frame key old⟩
  · rintro ⟨_,_,_,_,_,_,_,_,_,all⟩
    obtain ⟨_,_,_,_,_,_,_,ev⟩ := all 0
    exact ev.1.prior.prior.prior.prior.prior.prior.prior.prior.prior.prior.prior.prior.prior.prior.prior.prior.prior.prior.prior.prior.prior.prior.prior.prior.prior.prior.prior.prior.prior.prior.prior.initial.inputs

theorem pencil_agreement (x : X) :
    WithPencil Q e f i x ↔ WithRole Q e f i x :=
  (pencilBook_iff x).trans (roleBook_iff x).symm

theorem pencil_support : SupportedPencil Q e f i ↔ SupportedRole Q e f i :=
  supported_pencil.symm.trans supported_role

open OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State in
theorem pencil_levels : SupportedPencil Q e f i ∧ Direction.Sweep Q e ↔
    (∃ o K, PencilCandidate Q K e f o) ∧ PhaseImage Q e i ∧ TwinRepresentative Q e f ∧
    Continuity.Cover Q e ∧ Continuity.Settled Q e :=
  (and_congr pencil_support Iff.rfl).trans (role_levels.trans
    (and_congr (exists_congr fun _ => exists_congr fun _ => pencil_candidate_iff.symm) Iff.rfl))

open OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State in
theorem pencil_exists : (∃ j, SupportedPencil Q e f j ∧ Direction.Sweep Q e) ↔
    (∃ o K, PencilCandidate Q K e f o) ∧ TwinRepresentative Q e f ∧
    Continuity.Cover Q e ∧ Continuity.Settled Q e :=
  (exists_congr fun _ => and_congr pencil_support Iff.rfl).trans (role_exists.trans
    (and_congr (exists_congr fun _ => exists_congr fun _ => pencil_candidate_iff.symm) Iff.rfl))

#print axioms PencilLevels
#print axioms WithPencil
#print axioms pencilBook_justified
#print axioms pencilBook_iff
#print axioms pencilBook_original
#print axioms PencilEvidence
#print axioms pencilBook_read
#print axioms PencilRuns
#print axioms runPencil
#print axioms SupportedPencil
#print axioms supported_pencil
#print axioms pencil_agreement
#print axioms pencil_support
#print axioms pencil_levels
#print axioms pencil_exists
end Concise.NativeIncidenceDiagram.LocalBook.Profile
