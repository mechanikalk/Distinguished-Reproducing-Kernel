import NativeTransposePivot

/-! Generate compact labels from a pairing read on movable probes, one forward movement and two centred products. A single origin output suffices to start the reversible geometry. -/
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

def ProbeOrbit (Q : X → X → Prop) (e o u : X) :=
  ∃ M, Generation.Parallel Q M ∧ M o o ∧ M e u

def MovementCell (Q : X → X → Prop) (e f o x y z : X) :=
  ∃ a b c, ImagePoint Q e o a ∧ ReadPair Q e o x y a ∧ ShiftAdd Q e f o e a b ∧
    CentreMul Q e f o b b c ∧ CentreMul Q e f o c b z

def MatchesOrbit (Q : X → X → Prop) (e o x y : X) :=
  ∀ t, Radial Q e t → ProbeOrbit Q e o t → (Q x t ↔ Q y t)

def Distinguished (Q : X → X → Prop) (e f o : X) :=
  ∀ x y, (Quiet Q f o x ∨ Radial Q e x) → Radial Q e y → Quiet Q f o y →
    ImagePoint Q e o y → MatchesOrbit Q e o x y → x=y

theorem movement_cell (p : Spine Q e f o) (x y z : X) :
    MovementCell Q e f o x y z ↔ Dual Q e true x y z := by
  constructor
  · rintro ⟨_,_,_,_,r,s,t,v⟩
    exact ⟨_,⟨_,(read_pair p _ _ _).mp r,(shift_add p _ _ _).mp s⟩,_,
      (centre_mul p _ _ _).mp t,(centre_mul p _ _ _).mp v⟩
  rintro ⟨b,⟨a,r,s⟩,k⟩
  obtain ⟨_,t,v⟩ := (show Cube Q e b z from k)
  exact ⟨_,_,_,(spine_image p _).mpr r.1,(read_pair p _ _ _).mpr r,(shift_add p _ _ _).mpr s,
    (centre_mul p _ _ _).mpr t,(centre_mul p _ _ _).mpr v⟩

theorem movement_zero (d : MotionCore Q e f o) (ne : ¬ Origin Q e)
    (k : MovementCell Q e f o x y o) : Spine Q e f o := by
  obtain ⟨_,b,c,_,_,s,h,r⟩ := k
  have z : b=o := (zero_product d r).elim
    (fun t => (zero_product d (t ▸ h : CentreMul Q e f o b b o)).elim id id) id
  exact zero_shift_spine d ne (z ▸ s)

theorem orbit_match (h : ReadPair Q e o x e a) : MatchesOrbit Q e o a x := by
  rintro t _ ⟨_,m,mo,mt⟩
  exact h.2 _ _ _ m mo mt mt

theorem orbit_full (p : Spine Q e f o) (s : MatchesOrbit Q e o x y) : Same Q e x y := by
  intro t r
  rcases (spine_image p t).mpr r with rfl|v
  · exact ⟨fun h => (p.origin _ (p.symmetric h)).elim,fun h => (p.origin _ (p.symmetric h)).elim⟩
  exact s _ r v

theorem distinguished_spine (p : Spine Q e f o) : Distinguished Q e f o :=
  fun _ _ h r _ _ s => p.axis_unique (h.elim (spine_quiet p _).mp id) r (orbit_full p s)

theorem cell_projection (ho : Origin Q o) (g : MovementCell Q e f o x e z) :
    ∃ a, ImagePoint Q e o a ∧ Radial Q e a ∧ Quiet Q f o a ∧ MatchesOrbit Q e o a x := by
  obtain ⟨_,_,_,i,r,⟨_,_,_,_,m,_,h⟩,t,_⟩ := g
  have v := link (m.stays h) (flip t.1)
  exact ⟨_,i,r.1,fun _ l _ k => ho _ ((v _ l).mp k),orbit_match r⟩

#print axioms ProbeOrbit
#print axioms MovementCell
#print axioms MatchesOrbit
#print axioms Distinguished
#print axioms movement_cell
#print axioms movement_zero
#print axioms orbit_match
#print axioms orbit_full
#print axioms distinguished_spine
#print axioms cell_projection
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
