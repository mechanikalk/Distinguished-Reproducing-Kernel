import NativePolarTransportRegenerate

/-! The table is determined for fixed incidences and unit, independently of the second mark. Existence of a representation remains a separate question. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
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

theorem unique_tests (p : Spine Q e f o) (a : Anchor Q e) :
    Consistent Q e f ↔
    ∃ K, Tests Q e f K ∧ ∀ L, Tests Q e f L → Agree L K := by
  constructor
  · intro u
    have c : Abelian Q e f := consistent_comm p a u
    exact ⟨Dual Q e true,(tests_iff p a).mpr ⟨c,fun _ _ _ => Iff.rfl⟩,fun _ => tests_agree p a⟩
  · rintro ⟨_,k,_⟩
    exact k.consistent p a

theorem generate_iff :
    (Spine Q e f o ∧ Anchor Q e ∧ Consistent Q e f) ↔
      ∃ K L, Partners K L e f o ∧ Equivalent Q (KernelEdges K) := by
  constructor
  · rintro ⟨p,a,u⟩
    have c : Abelian Q e f := consistent_comm p a u
    exact ⟨Dual Q e true,Dual Q e false,regenerate p a c (fun _ _ _ => Iff.rfl)
      (fun _ _ _ => Iff.rfl),dual_edges p a c⟩
  · rintro ⟨_,_,h,g⟩
    obtain ⟨p,a,c,_⟩ := partners_iff.mp h
    have s := spine_under g.reverse p
    have b : Anchor Q e := by
      obtain ⟨_,_,t,r,u,v⟩ := a
      exact ⟨_,_,(g.origin _).mpr t,(g.radial _ _).mpr r,(g.sum _ _ _).mpr u,(g _ _).mpr v⟩
    have j := (central_iff p).mpr c
    exact ⟨s,b,(consistent_iff s b).mpr ((central_iff s).mp
      (fun _ _ m n => j _ _ (parallel_under g m) (parallel_under g n)))⟩

theorem Partners.unique (h : Partners K L e f o) (r : Partners A B e g i)
    (t : Equivalent (KernelEdges K) (KernelEdges A)) : Agree K A ∧ Agree L B := by
  obtain ⟨_,_,_,k,l⟩ := partners_iff.mp h
  obtain ⟨_,_,_,a,b⟩ := partners_iff.mp r
  exact ⟨fun x y z => (k x y z).trans ((t.dual e true x y z).trans (a x y z).symm),
    fun x y z => (l x y z).trans ((t.dual e false x y z).trans (b x y z).symm)⟩

theorem Partners.flags (h : Partners K L e f o) :
    let p := h.1.spine
    Paired (Table K Flag.point) (Table L Flag.point) (east p) (north p) (center p) := by
  obtain ⟨p,a,c,k,l⟩ := partners_iff.mp h
  exact draw_pair (flag_drawing p a c)
    (fun x y z => (k _ _ _).trans (dual_on_flags p a true x y z).symm)
    (fun x y z => (l _ _ _).trans (dual_on_flags p a false x y z).symm)

theorem Partners.separate (h : Partners K L e f o) : ¬ Agree K L :=
  fun eq => h.flags.separate (fun _ _ _ => eq _ _ _)

theorem realization :
    (∃ (Y : Type) (K : Y → Y → Y → Prop), ∃ e f o, Datum K e f o) ↔
    (∃ (Y : Type) (Q : Y → Y → Prop), ∃ e f, Planar Q e f) := by
  constructor
  · rintro ⟨_,_,_,_,_,h⟩
    obtain ⟨p,a,c,_⟩ := datum_iff.mp h
    exact ⟨_,_,_,_,(flag_drawing p a c).plane⟩
  · rintro ⟨_,_,_,_,d⟩
    obtain ⟨_,ho⟩ := d.frame.origin
    obtain ⟨_,_,h,_⟩ := generate_iff.mp
      ⟨spine_of_planar d ho,d.anchor,consistent_of_planar d⟩
    exact ⟨_,_,_,_,_,h.1⟩

#print axioms unique_tests
#print axioms generate_iff
#print axioms Partners.unique
#print axioms Partners.flags
#print axioms Partners.separate
#print axioms realization
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
