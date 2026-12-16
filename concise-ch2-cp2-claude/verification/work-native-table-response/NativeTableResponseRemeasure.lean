import NativeTableResponseLimits

/-! Read the missing comparison and mark from a measurement, then compare areas of corresponding finite chart chords using any admissible frame. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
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
variable {e f g i j k x y z w o a b c d r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

def Remeasure (A : X → X → X → Prop) (x y z : X) :=
  let Q := Flow.Contact A
  ∃ e f o, Flow.UnitMark A e ∧ LocalSpine Q e f o ∧ Ratio Q e f x y z

def FromQuadrance (K : X → X → X → Prop) := Remeasure (ReadQ K)

def FromSpread (K : X → X → X → Prop) := Remeasure (ReadS K)

def Functional (K : X → X → X → Prop) :=
  ∀ x y z w, K x y z → K x y w → z=w

def Candidate (K : X → X → X → Prop) (e f o : X) :=
  Uncalibrated K e f o ∧ Functional K

theorem anchor_under (g : Equivalent Q P) (a : Anchor Q e) : Anchor P e := by
  obtain ⟨_,_,h,r,s,n⟩ := a
  exact ⟨_,_,(g.origin _).mp h,(g.radial _ _).mp r,(g.sum _ _ _).mp s,(g _ _).mp n⟩

theorem central_under (g : Equivalent Q P) (c : Central Q e o) : Central P e o :=
  fun _ _ m n => c _ _ (parallel_under g.reverse m) (parallel_under g.reverse n)

theorem remeasure (p : Spine Q e f o) (a : Anchor Q e) (c : Abelian Q e f)
    (ch : Flow.Channel Q e A) : Agree (Remeasure A) (Dual Q e true) := by
  obtain ⟨rel,unit⟩ := identify p a c ch
  have s := spine_under rel p
  have norm := anchor_under rel a
  have comm := central_under rel ((central_iff p).mpr c)
  intro x y z
  apply Iff.trans _ (rel.dual e true x y z).symm
  constructor
  · rintro ⟨j,_,_,u,l,v⟩
    obtain rfl := (unit j).mp u
    obtain rfl := s.pin l.origin
    exact ((signed_equations l.spine norm ((central_iff l.spine).mp comm) true).1 x y z).mp v
  · intro v
    exact ⟨e,f,o,(unit e).mpr rfl,s.local_spine,
      ((signed_equations s norm ((central_iff s).mp comm) true).1 x y z).mpr v⟩

#print axioms Remeasure
#print axioms FromQuadrance
#print axioms FromSpread
#print axioms Functional
#print axioms Candidate
#print axioms anchor_under
#print axioms central_under
#print axioms remeasure
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
