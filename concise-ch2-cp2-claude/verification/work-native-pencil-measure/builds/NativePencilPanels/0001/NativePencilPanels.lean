import NativePencilMotions

/-! Read both grid columns under the same geometric moves and propagate the diagonal alongside the observation. -/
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

def PencilPanel (Q : X → X → Prop) (e f o a b c d : X) :=
  ∃ x y u v, Grid Q e f a o x ∧ Grid Q e f o b y ∧ Grid Q e f c o u ∧ Grid Q e f o d v ∧
    PencilPath Q o x y u v

def PencilTrack (Q : X → X → Prop) (e f o b h z t : X) :=
  ∀ P : X → X → Prop, P e e →
    (∀ x y u v, P x y → PencilPanel Q e f o x b u e → PencilPanel Q e f o y h v e → P u v) →
    P z t

def PencilRule (Q : X → X → Prop) (K : X → X → X → Prop) (e f o : X)
    (L : X → X → X → Prop) (x y z : X) :=
  ∃ h t b, ShiftEntry Q e f o e e h ∧ (TableReturnTo Q K e f o t ∨ L e e t) ∧
    ShiftEntry Q e f o x y b ∧ PencilTrack Q e f o b h z t

def Consequence (Q : X → X → Prop) (K : X → X → X → Prop) (e f o x y z : X) :=
  ∀ L, Subtable (PencilRule Q K e f o L) L → L x y z

def PencilFixed (K : X → X → X → Prop) (e f o : X) :=
  let Q := Participation K
  PencilSite Q e f o ∧ Populated K ∧ Agree K (Consequence Q K e f o)

theorem pencil_panel (p : Spine Q e f o) (a b c d : X) :
    PencilPanel Q e f o a b c d ↔ PanelMove Q e f o a b c d :=
  exists_congr fun x => exists_congr fun y => exists_congr fun u => exists_congr fun v =>
    and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (pencil_path p x y u v))))

theorem pencil_track (p : Spine Q e f o) (b h z t : X) :
    PencilTrack Q e f o b h z t ↔ PanelTrack Q e f o b h z t :=
  ⟨fun k P s step => k P s fun x y u v l m n =>
    step x y u v l ((pencil_panel p _ _ _ _).mp m) ((pencil_panel p _ _ _ _).mp n),
   fun k P s step => k P s fun x y u v l m n =>
    step x y u v l ((pencil_panel p _ _ _ _).mpr m) ((pencil_panel p _ _ _ _).mpr n)⟩

theorem pencil_rule (p : Spine Q e f o) (K L : X → X → X → Prop) :
    Agree (PencilRule Q K e f o L) (StepTable Q K e f o L) :=
  fun _ _ z => exists_congr fun h => exists_congr fun t => exists_congr fun b =>
    and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (pencil_track p b h z t)))

theorem consequence_iff (p : Spine Q e f o) (K : X → X → X → Prop) :
    Agree (Consequence Q K e f o) (Derives Q K e f o) :=
  fun _ _ _ => ⟨fun r L h => r L fun x y z v => h x y z ((pencil_rule p K L x y z).mp v),
    fun r L h => r L fun x y z v => h x y z ((pencil_rule p K L x y z).mpr v)⟩

#print axioms PencilPanel
#print axioms PencilTrack
#print axioms PencilRule
#print axioms Consequence
#print axioms PencilFixed
#print axioms pencil_panel
#print axioms pencil_track
#print axioms pencil_rule
#print axioms consequence_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
