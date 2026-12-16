import NativeTotalReport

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
def TotalLevels (Q : X → X → Prop) (e f i : X) :=
  AllDepths Q e f i (fun _ => TotalReport Q e f i)

def WithTotal (Q : X → X → Prop) (e f i : X) := Attach Q e f i (TotalLevels Q e f i)

theorem totalBook_justified (Q : X → X → Prop) (e f i : X) :
    Justified Q e f i (TotalLevels Q e f i) :=
  (depths_iff.mpr ((criterion Q e f i _).1.mpr (fun h _ => total_report h))).justified

theorem totalBook_iff (x : X) : WithTotal Q e f i x ↔ Checked Q e f i x :=
  ((totalBook_justified Q e f i).2.2.1 x).trans (checked_iff x).symm

theorem totalBook_original (frame : Axis.Frame Q e f i) {m : Nat} (key : Numeral Q e f m x)
    (lt : m<20) : WithTotal Q e f i x ↔ readings Q e f i m :=
  (totalBook_iff x).trans (checked_original frame key lt)

def TotalEvidence (Q : X → X → Prop) (e f i : X) :=
  TotalReport Q e f i ∧
  (∀ k, Justified Q e f i (Iterate Q e f i (fun _ => TotalReport Q e f i) k)) ∧
  Justified Q e f i (TotalLevels Q e f i)

theorem totalBook_read (key : Numeral Q e f (levels Q e f i n).count x)
    (out : WithTotal Q e f i x) : TotalEvidence Q e f i :=
  ⟨(out.2 n key).read.1,(out.2 n key).read.2,(family_closed.mp (out.2 n key)).2⟩

def TotalRuns (Q : X → X → Prop) (e f i t o a b : X) :=
  let V := WithTotal Q e f i
  Holds Q e f V a ∧ (¬ Hit Q e f b a) ∧
  (∃ r d y k s, Cell Q e f a b r ∧ Cell Q e f r t d ∧
      Manual Q e f d ∧ Models Q e f V d ∧
      Cell Q e f b o y ∧ Cell Q e f k o s ∧ Accept Q e f d a y s ∧ V b) ∧
  TotalEvidence Q e f i

theorem runTotal (frame : Axis.Frame Q e f i) (key : Numeral Q e f (levels Q e f i n).count y)
    (old : CompletedStep Q e f i t o x y) : TotalRuns Q e f i t o x y := by
  obtain ⟨ins,missing,⟨r,d,w,k,s,c,add,m,model,target,script,ok,_⟩,_⟩ := old
  have mdl : Models Q e f (WithTotal Q e f i) d := (totalBook_justified Q e f i).2.2.2.1 d |>.mpr model
  have truth : Holds Q e f (WithTotal Q e f i) x :=
    fun z hit => ((totalBook_justified Q e f i).2.2.1 z).mpr (ins z hit)
  have out := accepted_output frame mdl truth target ok
  exact ⟨truth,missing,⟨r,d,w,k,s,c,add,m,mdl,target,script,ok,out⟩,totalBook_read key out⟩

def SupportedTotal (Q : X → X → Prop) (e f i : X) :=
  let V := WithTotal Q e f i
  Membership Q e f i ∧ ∃ t, Initial Q e f t ∧ Support Q e f t V ∧ (∃ x, V x) ∧
    (∀ o, Origin Q o → ∀ x, V x ↔ Axis.Repairs Q e f t V o x) ∧
    (∀ W, Support Q e f t W → (∃ x, W x) → ∀ x, W x ↔ V x) ∧
    ∃ o, Origin Q o ∧ ∀ n, ∃ a b, Pack Q e f (Before (levels Q e f i n).count) a ∧
      Numeral Q e f (levels Q e f i n).count b ∧ TotalRuns Q e f i t o a b

theorem supported_total : Three Q e f i ↔ SupportedTotal Q e f i := by
  constructor
  · intro h
    obtain ⟨t,table,g⟩ := (recover h).book
    obtain ⟨mem,sup,⟨x,hx⟩,_,unique,_⟩ := (fold_back table).mp g
    have support := (support_congr (totalBook_iff (Q:=Q) (e:=e) (f:=f) (i:=i)) (t:=t)).mpr sup
    have frame := from_pressure (pressure_iff.mpr h)
    obtain ⟨o,ho,steps⟩ := all_steps table g
    refine ⟨mem,t,table,support,⟨x,(totalBook_iff x).mpr hx⟩,
      (internal frame).recover t table _ support,
      fun W s ex y => (unique W s ex y).trans (totalBook_iff y).symm,o,ho,?_⟩
    intro n
    obtain ⟨a,b,p,key,old⟩ := steps n
    exact ⟨a,b,p,key,runTotal frame key old⟩
  · rintro ⟨_,_,_,_,_,_,_,_,_,all⟩
    obtain ⟨_,_,_,_,_,_,_,ev⟩ := all 0
    exact ev.1.prior.prior.prior.prior.prior.prior.prior.prior.prior.prior.prior.prior.prior.prior.prior.prior.prior.prior.prior.prior.prior.prior.prior.prior.prior.prior.prior.prior.prior.prior.prior.prior.prior.initial.inputs

theorem total_agreement (x : X) :
    WithTotal Q e f i x ↔ WithSight Q e f i x :=
  (totalBook_iff x).trans (sightBook_iff x).symm

theorem total_support : SupportedTotal Q e f i ↔ SupportedSight Q e f i :=
  supported_total.symm.trans supported_sight

open OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State in
theorem total_levels : SupportedTotal Q e f i ∧ Direction.Sweep Q e ↔
    (∃ o, TotalSupport Q e f o) ∧ PhaseImage Q e i :=
  (and_congr total_support Iff.rfl).trans total_support_levels

open OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State in
theorem total_exists : (∃ j, SupportedTotal Q e f j ∧ Direction.Sweep Q e) ↔
    ∃ o, TotalSupport Q e f o :=
  (exists_congr fun _ => and_congr total_support Iff.rfl).trans total_support_exists

#print axioms TotalLevels
#print axioms WithTotal
#print axioms totalBook_justified
#print axioms totalBook_iff
#print axioms totalBook_original
#print axioms TotalEvidence
#print axioms totalBook_read
#print axioms TotalRuns
#print axioms runTotal
#print axioms SupportedTotal
#print axioms supported_total
#print axioms total_agreement
#print axioms total_support
#print axioms total_levels
#print axioms total_exists
end Concise.NativeIncidenceDiagram.LocalBook.Profile
