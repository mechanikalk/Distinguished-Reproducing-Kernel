import NativeSightTests

/-! A completed observation leaves neither a changed incidence nor a demonstrably moved point. The test concerns only the motions remaining at termination. -/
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

def Finished (Q : X → X → Prop) (G : (X → X → Prop) → Prop) :=
  ∀ D, G D → ∀ x y, D x y → SameRow Q x y ∧ ¬ x≠y

def RunTo (Q : X → X → Prop) (K : X → X → X → Prop) (e f o t : X) :=
  ∃ u F x, Scan Q K (BackProjection Q e f o) e o t F x u ∧ Finished Q F ∧ SameRow Q u e

def SightRule (Q : X → X → Prop) (K : X → X → X → Prop) (e f o : X)
    (L : X → X → X → Prop) (x y z : X) :=
  ∃ h t b, ShiftEntry Q e f o e e h ∧ (RunTo Q K e f o t ∨ L e e t) ∧
    ShiftEntry Q e f o x y b ∧ PencilTrack Q e f o b h z t

def SightRead (Q : X → X → Prop) (K : X → X → X → Prop) (e f o x y z : X) :=
  ∀ L, Subtable (SightRule Q K e f o L) L → L x y z

theorem run_to_iff (thin : Thin Q) (K : X → X → X → Prop) (e f o t : X) :
    RunTo Q K e f o t ↔ TableReturnTo Q K e f o t := by
  constructor
  · rintro ⟨u,F,x,w,s,l⟩
    exact ⟨u,⟨F,x,w,fun D h a b v => (s D h a b v).1⟩,l⟩
  rintro ⟨u,⟨F,x,w,s⟩,l⟩
  exact ⟨u,F,x,w,fun D h a b v => ⟨s D h a b v,thin (s D h a b v)⟩,l⟩

theorem sight_rule (thin : Thin Q) (K L : X → X → X → Prop) (e f o : X) :
    Agree (SightRule Q K e f o L) (PencilRule Q K e f o L) :=
  fun _ _ _ => exists_congr fun _ => exists_congr fun t => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr (or_congr (run_to_iff thin K e f o t) Iff.rfl) Iff.rfl)

theorem sight_read (thin : Thin Q) (K : X → X → X → Prop) (e f o : X) :
    Agree (SightRead Q K e f o) (Consequence Q K e f o) :=
  fun _ _ _ => ⟨fun r L h => r L fun x y z v => h x y z ((sight_rule thin K L e f o x y z).mp v),
    fun r L h => r L fun x y z v => h x y z ((sight_rule thin K L e f o x y z).mpr v)⟩

theorem sight_run (r : SightRead Q K e f o x y z) : ∃ t, RunTo Q K e f o t := by
  apply r (fun _ _ _ => ∃ t, RunTo Q K e f o t)
  rintro _ _ _ ⟨_,t,_,_,ret,_⟩
  exact ret.elim (fun v => ⟨t,v⟩) id

theorem sight_entry (r : SightRead Q K e f o x y z) : ∃ b, ShiftEntry Q e f o x y b := by
  apply r (fun a c _ => ∃ b, ShiftEntry Q e f o a c b)
  rintro _ _ _ ⟨_,_,b,_,_,j,_⟩
  exact ⟨b,j⟩

theorem run_persists (r : RunTo Q K e f o t) (d : Transport K D)
    (quiet : ∀ a, QuietAt Q a D) {x y : X} (v : D x y) : ¬ x≠y := by
  obtain ⟨_,_,_,s,finish,_⟩ := r
  exact (finish D (s (fun G _ _ => G D) d (fun _ _ _ a _ h _ _ _ => ⟨h,quiet a⟩)) x y v).2

#print axioms Finished
#print axioms RunTo
#print axioms SightRule
#print axioms SightRead
#print axioms run_to_iff
#print axioms sight_rule
#print axioms sight_read
#print axioms sight_run
#print axioms sight_entry
#print axioms run_persists
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
