import NativeWholeSingle
import NativeWholePhase

/-! Coverage supplies both phases. The signed drawing keeps its contact, coverage and settling conditions. -/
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

theorem reverse_agree (eq : Agree K L) : Agree (ReverseValue Q e K) (ReverseValue Q e L) :=
  fun x y z => exists_congr fun u => exists_congr fun t =>
    and_congr Iff.rfl (and_congr (eq u y t) Iff.rfl)

theorem return_closed : ClosedDrawing K ↔
    ∃ e f o, let Q := TableEdges K
      let T := Recompute Q (ProbeSymmetry Q) e f o
      SharedEdge Q e f o ∧ OrbitPlane.Contact Q e f ∧
      Continuity.Cover Q e ∧ Settled Q e ∧ (Agree K T ∨ Agree K (ReverseValue Q e T)) := by
  apply orbit_closed.trans
  constructor
  · rintro ⟨e,f,o,_,⟨_,g⟩,_,b,c,s,l⟩
    have d := g.near.tests
    have v := recompute_renew d
    exact ⟨e,f,o,single_contact_iff.mpr d,b,c,s,l.imp
      (fun h x y z => (h x y z).trans (v x y z).symm)
      (fun h x y z => (h x y z).trans (reverse_agree v x y z).symm)⟩
  rintro ⟨e,f,o,g,b,c,s,l⟩
  have d := single_contact_iff.mp g
  have v := recompute_renew d
  obtain ⟨_,i,_,_,_,ph⟩ := covered_phases d c
  exact ⟨e,f,o,i,⟨_,(renew_output d).1⟩,(ph i).mpr (.inl rfl),b,c,s,l.imp
    (fun h x y z => (h x y z).trans (v x y z))
    (fun h x y z => (h x y z).trans (reverse_agree v x y z))⟩

theorem return_flags (g : Reproduces K e f o) :
    let p := (reproduces_iff.mp g).spine
    let Q := FlagPlane (KernelEdges K) e f
    Cover Q (east p) → Settled Q (east p) →
      ∃ L, Partners K L e f o ∧
        ClosedDrawing (Table K (Flag.point (Q:=KernelEdges K) (e:=e) (f:=f))) ∧
        ClosedDrawing (Table L (Flag.point (Q:=KernelEdges K) (e:=e) (f:=f))) ∧
        ∀ j, Generator Q (east p) j ↔ SupportedOrbit Q (east p) (north p) j := by
  obtain ⟨L,h,_⟩ := Polar.bootstrap.mp (reproduces_iff.mp g)
  have k := closure_iff.mp h
  intro _ _ cov s
  obtain ⟨l,r,sup,_⟩ := k.solution cov s
  exact ⟨L,k,l,r,fun _ => (sup _).trans (supported_polarTransport.symm.trans supported_orbit)⟩

#print axioms reverse_agree
#print axioms return_closed
#print axioms return_flags
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
