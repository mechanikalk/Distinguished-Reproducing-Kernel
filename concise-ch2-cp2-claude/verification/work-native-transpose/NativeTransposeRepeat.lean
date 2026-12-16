import NativeTransposeFold

/-! The projection and decoding process stabilizes in one step even for inputs admitting no readings. Uniqueness is relative to the same observations. -/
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

def Rebuilt (K : X → X → X → Prop) := FoldCells K MovementCell

def SameReadings (K L : X → X → X → Prop) :=
  ∀ A, Projects K A ↔ Projects L A

theorem project_rebuilt : SameReadings K (Rebuilt K) := by
  intro A
  constructor
  · intro v
    obtain ⟨_,_,_,t,g⟩ := v
    exact t.recover.projects.mpr g
  intro v
  have d := v
  obtain ⟨a,i,j,w,_⟩ := d
  have r := (w.1 j a).mpr ⟨rfl,rfl⟩ j
  obtain ⟨_,⟨_,_,_,t,_⟩,_⟩ := r
  exact t.projects.mpr (t.recover.projects.mp v)

theorem fold_agree (v : SameReadings K L)
    (op : (X → X → Prop) → X → X → X → X → X → X → Prop) :
    Agree (FoldCells K op) (FoldCells L op) :=
  fun _ _ _ => exists_congr fun A => and_congr (v A) Iff.rfl

theorem repeat_ops (K : X → X → X → Prop) :
    (∀ op, Agree (FoldCells K op) (FoldCells (Rebuilt K) op)) ∧
    ∀ x y, FoldInverse K x y ↔ FoldInverse (Rebuilt K) x y :=
  ⟨fold_agree project_rebuilt,fun _ _ => exists_congr fun A => and_congr (project_rebuilt A) Iff.rfl⟩

theorem idempotent_rebuild (K : X → X → X → Prop) :
    Agree (Rebuilt K) (Rebuilt (Rebuilt K)) :=
  (repeat_ops K).1 MovementCell

theorem project_live : LiveReading (Rebuilt K) ↔ ∃ A, Projects K A := by
  refine ⟨fun ⟨_,_,_,_,h,_⟩ => ⟨_,h⟩,?_⟩
  rintro ⟨_,_,_,_,t,_⟩
  obtain ⟨_,_,v⟩ := (transpose_model.mpr (t.recover.under t.recover.both.1)).1.1.used
  exact ⟨_,_,_,v⟩

theorem rebuilt_unique (g : Agree L (Rebuilt L))
    (v : SameReadings K L) : Agree (Rebuilt K) L :=
  fun x y z => (fold_agree v MovementCell x y z).trans (g x y z).symm

theorem live_unique (k : ∃ A, Projects K A) :
    LiveReading (Rebuilt K) ∧ Agree (Rebuilt K) (Rebuilt (Rebuilt K)) ∧
    SameReadings K (Rebuilt K) ∧ ∀ L, Agree L (Rebuilt L) → SameReadings K L → Agree (Rebuilt K) L :=
  ⟨project_live.mpr k,idempotent_rebuild K,project_rebuilt,fun _ => rebuilt_unique⟩

theorem rebuilt_datum :
    LiveReading K ∧ Agree K (Rebuilt K) ↔ ∃ e f o, Datum K e f o :=
  fold_fixed.symm.trans (exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => transpose_datum)

#print axioms Rebuilt
#print axioms SameReadings
#print axioms project_rebuilt
#print axioms fold_agree
#print axioms repeat_ops
#print axioms idempotent_rebuild
#print axioms project_live
#print axioms rebuilt_unique
#print axioms live_unique
#print axioms rebuilt_datum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
