import NativeSignedMeasuresBase
import NativeSignedMeasuresContact
import NativeSignedMeasuresZeros

/-! Contact with the opposite is exactly the excluded locus of the negative sign. A split on the recovered axis suffices to prove the converse constructively. -/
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
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

def FreePair (Q : X → X → Prop) (x y : X) := (¬ ContactUnit Q x) ∧ ¬ ContactUnit Q y

def MissingDiagonal (A : X → X → X → Prop) (x : X) := ¬ ∃ z, A x x z

def OppositeContact (Q : X → X → Prop) (x y : X) := ∃ z, HalfTurn Q x z ∧ Q z y

variable (p : Spine Q e f o) (a : Anchor Q e)
include p a

theorem pole_zero (v : Projective.form Q e false x x z) :
    Origin Q z ↔ ContactUnit Q x :=
  (pole_form p v).trans (pole_pair p a x).symm

theorem contact_split (x : X) : ContactUnit Q x ∨ ¬ ContactUnit Q x := by
  obtain ⟨_,r,v,_⟩ := form_value p false x x
  exact (p.split r).imp (pole_zero p a v).mp (fun n c => n ((pole_zero p a v).mpr c))

theorem pole_domain (x y : X) : Projective.domain Q e false x y ↔ FreePair Q x y := by
  constructor
  · rintro ⟨_,⟨_,i,_,j,m⟩,nz⟩
    obtain ⟨l,r⟩ := live_factors p m nz
    exact ⟨fun c => l ((pole_zero p a i).mpr c),fun c => r ((pole_zero p a j).mpr c)⟩
  rintro ⟨l,r⟩
  obtain ⟨d,_,u,_⟩ := denom_value p false x y
  refine ⟨d,u,?_⟩
  obtain ⟨_,i,_,j,m⟩ := u
  exact p.product_nonzero (fun z => l ((pole_zero p a i).mp z))
    (fun z => r ((pole_zero p a j).mp z)) ((p.incidence.projective_times p.moves _ _ _).mp m)

theorem signed_domains (x y : X) : Determined Q e true x y ∧
    (Determined Q e false x y ↔ FreePair Q x y) :=
  ⟨(determined_iff p a).mpr (compact_domain p a x y),
    (determined_iff p a).trans (pole_domain p a x y)⟩

theorem absent_diagonal (x : X) :
    (MissingDiagonal (quadrance Q e false) x ↔ ContactUnit Q x) ∧
    (MissingDiagonal (spread Q e false) x ↔ ContactUnit Q x) := by
  have d := (signed_domains p a x x).2
  have v : (¬ Determined Q e false x x) ↔ ContactUnit Q x := by
    constructor
    · intro n
      exact (contact_split p a x).elim id (fun b => (n (d.mpr ⟨b,b⟩)).elim)
    exact fun c t => (d.mp t).1 c
  have t := projection_domains p a false x x
  exact ⟨(not_congr t.1).trans v,(not_congr t.2).trans v⟩

theorem pole_incidence (v : spread Q e false x y t) :
    Origin Q t ↔ OppositeContact Q x y :=
  (pole_spread p a v).trans (pole_cross p a x y).symm

#print axioms FreePair
#print axioms MissingDiagonal
#print axioms OppositeContact
#print axioms pole_zero
#print axioms contact_split
#print axioms pole_domain
#print axioms signed_domains
#print axioms absent_diagonal
#print axioms pole_incidence
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
