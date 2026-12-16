import NativeWholeMotion
import NativeWholeTrace
import NativeWholeProbes
import NativeWholePerp

/-! The stabilizer of a single point still changes rows. Two successive observations leave only motions invisible on incidence rows. -/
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

theorem probe_freedom (p : Spine Q e f o) (x : X) :
    ¬ Still Q (Stabilize (ProbeSymmetry Q) x) := by
  have k : PreservesProbes Q (Projective.pairing Q e) :=
    fun _ _ _ _ r => probe_pair p r
  obtain ⟨_,u,v,d,l,m,n⟩ := free_motion_of_spine p k x
  exact fun all => n (all _ ⟨(probe_symmetry_iff p).mpr d,l⟩ u v m)

theorem Still.blocks (p : Spine Q e f o) (g : Still Q G)
    (live : ¬ Origin Q y) (r : Reversible Q G y) : False := by
  obtain ⟨D,z,d,m,half⟩ := r
  exact live ((half_fixed p half (g D d y z m)).symm ▸ p.origin)

theorem reversible_iff (p : Spine Q e f o) (nx : ¬ Origin Q x) (ny : ¬ Origin Q y) :
    Reversible Q (Stabilize (ProbeSymmetry Q) x) y ↔ Same Q x o y := by
  refine ⟨fun ⟨_,_,⟨d,xx⟩,yz,neg⟩ => reversal_silent p nx d xx yz neg,fun r => ?_⟩
  obtain ⟨_,_,d,xx,yz,neg⟩ := silent_reversal_live p ny r
  exact ⟨_,_,⟨d,xx⟩,yz,neg⟩

theorem two_still (p : Spine Q e f o) (nx : ¬ Origin Q x) (ny : ¬ Origin Q y)
    (r : Same Q x o y) : Still Q (Stabilize (Stabilize (ProbeSymmetry Q) x) y) :=
  fun _ ⟨⟨d,xx⟩,yy⟩ _ _ uv => probe_pin_live p nx ny r d xx yy uv

def ReadCases (Q : X → X → Prop) (A : X → X → X → X → Prop)
    (o t : X) (F : (X → X → Prop) → Prop) (x u : X) :=
  (x=o ∧ u=t ∧ F=ProbeSymmetry Q) ∨
  (Normal Q x ∧ A o x t u ∧ F=Stabilize (ProbeSymmetry Q) x) ∨
  (∃ y v, Normal Q y ∧ Normal Q x ∧ Same Q y o x ∧ A o y t v ∧ A y x v u ∧ Still Q F)

theorem Inspect.cases_of_probe (p : Spine Q e f o) (a : Anchor Q e)
    (w : Inspect Q (ProbeSymmetry Q) A e o t F x u) : ReadCases Q A o t F x u := by
  apply w (ReadCases Q A o t) (.inl ⟨rfl,rfl,rfl⟩)
  rintro H k b y v prev ⟨D,d,m⟩ turn move
  have n := probe_normal p a d m
  have ny := normal_live p n
  rcases prev with ⟨rfl,rfl,rfl⟩ | ⟨l,first,rfl⟩ | ⟨_,_,_,_,_,_,_,done⟩
  · exact .inr (.inl ⟨n,move,rfl⟩)
  · have nk := normal_live p l
    have r := (reversible_iff p nk ny).mp turn
    exact .inr (.inr ⟨_,_,l,n,r,first,move,two_still p nk ny r⟩)
  exact (done.blocks p ny turn).elim

theorem observed_pair (p : Spine Q e f o) (a : Anchor Q e)
    (w : CompleteRead Q (ProbeSymmetry Q) A e o t u) :
    ∃ x y v, Normal Q x ∧ Normal Q y ∧ Same Q x o y ∧ A o x t v ∧ A x y v u := by
  obtain ⟨_,x,run,still⟩ := w
  rcases run.cases_of_probe p a with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,l,n,r,m,k,_⟩
  · exact (probe_freedom p e (fun D d => still D d.1)).elim
  · exact (probe_freedom p x still).elim
  exact ⟨_,_,_,l,n,r,m,k⟩

#print axioms probe_freedom
#print axioms Still.blocks
#print axioms reversible_iff
#print axioms two_still
#print axioms ReadCases
#print axioms Inspect.cases_of_probe
#print axioms observed_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
