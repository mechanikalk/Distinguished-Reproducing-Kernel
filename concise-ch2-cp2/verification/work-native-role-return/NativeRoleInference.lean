import NativeRoleAlternative

/-! Generate propositions from observed returns and diagonal labels that have already been derived. Quantification is over all relations closed under the rule. -/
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
variable {e f g i j k x y z w o a b c r s t u v l d m n : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}


variable {M N D : X → X → Prop} {h : X} {B W : X → Prop} {A : X → X → X → X → Prop}
variable {G F H : (X → X → Prop) → Prop}

def StepTable (Q : X → X → Prop) (K : X → X → X → Prop) (e f o : X) (L : X → X → X → Prop) :=
  Evolve Q e f o (fun t => TableReturnTo Q K e f o t ∨ L e e t)

def Derives (Q : X → X → Prop) (K : X → X → X → Prop) (e f o x y z : X) :=
  ∀ L, Subtable (StepTable Q K e f o L) L → L x y z

def Founded (K : X → X → X → Prop) (e f o : X) :=
  let Q := Participation K
  PencilSite Q e f o ∧ Populated K ∧ Agree K (Derives Q K e f o)

theorem step_grows (Q : X → X → Prop) (K : X → X → X → Prop) (e f o : X)
    {T : X → X → X → Prop} (inc : Subtable L T) :
    Subtable (StepTable Q K e f o L) (StepTable Q K e f o T) := by
  rintro x y z ⟨h,t,b,v,r,k,m⟩
  exact ⟨h,t,b,v,r.imp id (inc e e t),k,m⟩

theorem derivation_closed (Q : X → X → Prop) (K : X → X → X → Prop) (e f o : X) :
    Subtable (StepTable Q K e f o (Derives Q K e f o)) (Derives Q K e f o) := by
  intro x y z r L j
  exact j _ _ _ (step_grows Q K e f o (L:=Derives Q K e f o)
    (fun _ _ _ k => k L j) x y z r)

theorem derivation_fixed (Q : X → X → Prop) (K : X → X → X → Prop) (e f o : X) :
    Agree (Derives Q K e f o) (StepTable Q K e f o (Derives Q K e f o)) := by
  have step := derivation_closed Q K e f o
  exact fun x y z => ⟨fun k => k _ (step_grows Q K e f o step),step x y z⟩

theorem derives_scan (Q : X → X → Prop) (K : X → X → X → Prop) (e f o : X) :
    Subtable (Observe Q K e f o) (Derives Q K e f o) := by
  rintro x y z ⟨h,t,b,v,r,k,m⟩
  exact derivation_closed Q K e f o x y z ⟨h,t,b,v,.inl r,k,m⟩

theorem rule_fixed (h : Agree K (Derives Q K e f o)) :
    Agree K (StepTable Q K e f o K) := by
  have eq := derivation_fixed Q K e f o
  intro x y z
  refine (h x y z).trans ((eq x y z).trans ?_)
  exact ⟨step_grows Q K e f o (fun i j k => (h i j k).mpr) x y z,
    step_grows Q K e f o (fun i j k => (h i j k).mp) x y z⟩

theorem Founded.expansion (g : Founded K e f o) :
    let Q := Participation K
    Expansion Q K e f o (fun t => TableReturnTo Q K e f o t ∨ K e e t) :=
  expand_at (pencil_weak g.1) (fun _ _ => participate) g.2.1 (rule_fixed g.2.2)

#print axioms StepTable
#print axioms Derives
#print axioms Founded
#print axioms step_grows
#print axioms derivation_closed
#print axioms derivation_fixed
#print axioms derives_scan
#print axioms rule_fixed
#print axioms Founded.expansion
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
