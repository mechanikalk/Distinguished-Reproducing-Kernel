import NativeShearBack
import NativeShearVanish

/-! Allow an arbitrary comparison relation preserved by the elementary moves. The only measured labels are on the pivot pencil. The return test compares the origin row with the unit column. -/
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

def ValueFrom (Q : X → X → Prop) (e f : X) (A : X → X → X → Prop) (x y z : X) :=
  Radial Q e z ∧ ∃ u v, Relay Q e x y e u ∧ Relay Q e x y f v ∧ A u v z

def Separates (Q : X → X → Prop) (e o : X) (K : X → X → X → Prop) :=
  ∀ a z, Radial Q e a → K a e o → ConstantRow K o z → Q a z ∧ ¬ K a e z

def ReturnsPair (Q : X → X → Prop) (e f o : X) (A : X → X → X → Prop) :=
  StablePair Q e f A ∧ Separates Q e o (ValueFrom Q e f A)

def Reconstructs (Q : X → X → Prop) (e f o : X) (K : X → X → X → Prop) :=
  MotionCore Q e f o ∧ (∃ M, Slide Q f M ∧ M o e) ∧
    ∃ A, ReturnsPair Q e f o A ∧ Agree K (ValueFrom Q e f A)

theorem Separates.feedback (s : Separates Q e o K) : FeedsBack Q e o K :=
  fun _ _ r g t => (s _ _ r g t).1

theorem included_value (p : Spine Q e f o) (s : StablePair Q e f A) :
    Subtable (Recorded Q e f) (ValueFrom Q e f A) := by
  rintro x y z ⟨u,v,r,t,g⟩
  exact ⟨seed_radial p g,u,v,r,t,g A s⟩

theorem returned_seed (p : Spine Q e f o) (s : ReturnsPair Q e f o A) :
    DeterminateAt Q e A e f := by
  obtain ⟨a,ra,_,g⟩ := origin_probe p
  have k := included_value p s.1 a e _ g
  have hit {z} (r : Radial Q e z) (v : A e f z) : Q a z :=
    s.2.feedback a z ra k (fun y => ⟨r,e,f,(relay_iff p).mpr (tangent_origin p y e),
      (relay_iff p).mpr (tangent_origin p y f),v⟩)
  have nz : ¬ Origin Q a := fun t => t _ (hit (.inl rfl) s.1.seed)
  intro u v ru rv c d
  exact p.axis_unique ru rv ((p.change ra nz _ _).mp
    (form_same p (p.symmetric (hit ru c)) (p.symmetric (hit rv d))))

#print axioms ValueFrom
#print axioms Separates
#print axioms ReturnsPair
#print axioms Reconstructs
#print axioms Separates.feedback
#print axioms included_value
#print axioms returned_seed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
