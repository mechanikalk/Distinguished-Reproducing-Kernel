import NativeAreaDomain
import NativeAreaSigned
import NativeAreaWedge

/-! Measure on any one nondegenerate pair. Assign the exceptional value only where the chart has no point. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable (p : ReciprocalPanel Q e f i)
include p

def Measured (Q : X → X → Prop) (e f x y z : X) :=
  ∃ u w r s a c, Area Q e f u w a ∧ ¬ Origin Q a ∧
    Secant Q e f x y u r ∧ Secant Q e f x y w s ∧ Area Q e f r s c ∧ Times Q e f z a c

def Ratio (Q : X → X → Prop) (e f x y z : X) :=
  Measured Q e f x y z ∨ ((¬ ∃ a, ChartAt Q e f x y a) ∧ Origin Q z)

theorem volume_total (x y : X) : ∃ d, Volume Q e f x y d := by
  obtain ⟨r,sr⟩ := stretch_exists p x y e
  obtain ⟨s,ss⟩ := stretch_exists p x y f
  obtain ⟨_,a⟩ := wedge_total p r s
  exact ⟨_,_,sr,_,ss,a⟩

theorem measure_forces (test : Measured Q e f x y z) : Volume Q e f x y z := by
  obtain ⟨_,_,_,_,_,_,a,n,left,right,c,t⟩ := test
  obtain ⟨_,v⟩ := volume_total p x y
  have eq := wedge_image p v (secant_forces p left) (secant_forces p right) a c
  exact p.moves.right_cancel p.reflection p.projection p.no_box n eq t ▸ v

theorem measure_frame (clean : ¬ Q e e) (reg : ¬ Q x y) (v : Volume Q e f x y z) :
    Measured Q e f x y z := by
  obtain ⟨_,a,_,b,c⟩ := v
  exact ⟨_,_,_,_,_,_,wedge_frame p,p.incidence.unit,(secant_iff p clean _ _ _ _).mpr ⟨reg,a⟩,
    (secant_iff p clean _ _ _ _).mpr ⟨reg,b⟩,c,p.moves.times_one p.reflection (wedge_axis p c)⟩

theorem ratio_iff (clean : ¬ Q e e) (x y z : X) : Ratio Q e f x y z ↔ Volume Q e f x y z := by
  obtain ⟨d,v⟩ := volume_total p x y
  obtain ⟨h,base,cube⟩ := (volume_iff p x y d).mp v
  obtain ⟨_,m,r,s⟩ := p.toPanel
  constructor
  · rintro (test|⟨none,hz⟩)
    · exact measure_forces p test
    · rcases m.origin_split r (PencilMoves.signed_axis (s:=true) base) with zero|nz
      · exact m.zero_unique ((p.cube_zero cube).mpr zero) hz ▸ v
      · exact False.elim (none ((chart_domain p _ _).mpr ((regular_iff p _ _).mp ⟨_,base,nz⟩)))
  · intro test
    obtain ⟨_,g,b⟩ := (volume_iff p _ _ _).mp test
    rcases m.origin_split r (PencilMoves.signed_axis (s:=true) g) with zero|nz
    · exact .inr ⟨fun point => (chart_domain p _ _).mp point ((shift_zero p g).mp zero),
        (p.cube_zero b).mpr zero⟩
    · exact .inl (measure_frame p clean ((regular_iff p _ _).mp ⟨_,g,nz⟩) test)

#print axioms Measured
#print axioms Ratio

#print axioms volume_total
#print axioms measure_forces
#print axioms measure_frame
#print axioms ratio_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw
