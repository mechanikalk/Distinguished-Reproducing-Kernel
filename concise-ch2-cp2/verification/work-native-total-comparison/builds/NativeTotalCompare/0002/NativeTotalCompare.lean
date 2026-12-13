import NativeTotalTrip
import NativeTotalOrbit
import NativeTotalTrack

/-! One comparison procedure on the relation. It records each participating point on the unit axis before following the paired path. -/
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

def Address (K : X → X → X → Prop) (e x : X) := ∃ a, SymmetryPairing K e x e a

def JointRead (K : X → X → X → Prop) (e f o x y z : X) :=
  Address K e x ∧ Address K e y ∧
  ∃ h t b, JointEntry K e f o e e h ∧ JointStop K e f o t ∧
    JointEntry K e f o x y b ∧ JointTrack K e f o b h z t

def Transverse (K : X → X → X → Prop) (e f : X) :=
  ∀ a, Partner K e a → ¬ Links K f a

def FullReply (K L : X → X → X → Prop) :=
  ∃ e f o, Trial K e f o ∧ Transverse K e f ∧ L=SaturatedRead K e f (JointRead K e f o)

def WholeComparison (K : X → X → X → Prop) := MatchesAll K (FullReply K)

theorem address_rows (e : X) (l : SameRow (Links K) x u) : Address K e x ↔ Address K e u :=
  exists_congr fun _ => ⟨joint_pair_rows l (fun _ => Iff.rfl),
    joint_pair_rows (fun t => (l t).symm) (fun _ => Iff.rfl)⟩

theorem joint_read_rows (e f o : X) (l : SameRow (Links K) x u) (r : SameRow (Links K) y v)
    (z : X) : JointRead K e f o x y z ↔ JointRead K e f o u v z :=
  and_congr (address_rows e l) (and_congr (address_rows e r)
    (exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
      and_congr Iff.rfl (and_congr Iff.rfl (and_congr (joint_entry_rows l r) Iff.rfl))))

theorem Trial.populated (p : Trial K e f o) : Populated K := ⟨o,e,e,p.1 e⟩

theorem full_seed (K : X → X → X → Prop) : ∀ L, FullReply K L → Populated K :=
  fun _ ⟨_,_,_,p,_⟩ => p.populated

theorem WholeComparison.live (m : WholeComparison K) : Populated K :=
  MatchesAll.live m (full_seed K)

theorem WholeComparison.trial (m : WholeComparison K) : ∃ e f o, Trial K e f o ∧ Transverse K e f := by
  obtain ⟨_,_,_,k⟩ := m.live
  obtain ⟨_,⟨_,_,_,p,r,_⟩,_⟩ := MatchesAll.member m k
  exact ⟨_,_,_,p,r⟩

theorem WholeComparison.restart (m : WholeComparison K) (p : Trial K e f o) (s : Transverse K e f) :
    Agree K (SaturatedRead K e f (JointRead K e f o)) :=
  MatchesAll.same m ⟨e,f,o,p,s,rfl⟩

theorem WholeComparison.motion (m : WholeComparison K) (p : Trial K e f o) (s : Transverse K e f) :
    Transport K (Variation K e f) := saturated_motion (m.restart p s)

theorem WholeComparison.read (m : WholeComparison K) (p : Trial K e f o) (s : Transverse K e f) :
    Agree K (JointRead K e f o) := by
  have eq := saturated_restore (L:=JointRead K e f o) (m.motion p s)
    (fun _ _ _ _ => joint_read_rows e f o)
  exact fun x y z => (m.restart p s x y z).trans (eq x y z)

theorem WholeComparison.address (m : WholeComparison K) (p : Trial K e f o) (s : Transverse K e f) (x : X) :
    Address K e x := ((m.read p s o x e).mp (p.1 x)).2.1

#print axioms Address
#print axioms JointRead
#print axioms Transverse
#print axioms FullReply
#print axioms WholeComparison
#print axioms address_rows
#print axioms joint_read_rows
#print axioms Trial.populated
#print axioms full_seed
#print axioms WholeComparison.live
#print axioms WholeComparison.trial
#print axioms WholeComparison.restart
#print axioms WholeComparison.motion
#print axioms WholeComparison.read
#print axioms WholeComparison.address
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
