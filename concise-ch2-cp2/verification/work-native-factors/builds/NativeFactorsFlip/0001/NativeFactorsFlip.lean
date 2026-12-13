import NativeFactorsOrder

/-! On a factor table with the tested pivot column, one reversal of arguments forces scalar commutativity. This proof uses no determinant or power law. -/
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

def FactorDatum (K : X → X → X → Prop) (e f o : X) :=
  FactorFixed K e f o ∧ Exchangeable K

theorem FactorDatum.start (h : FactorDatum K e f o) : Start (Touches K o) e f o := by
  obtain ⟨t,_,d⟩ := h
  obtain ⟨g,de⟩ := d.1 e
  have p := t.1.spine
  refine factor_start p t.1.anchor (Crosses.touches d o) de ?_
  intro x u _ dx
  obtain ⟨_,_,l,_⟩ := form_value p true e x
  exact ⟨_,l,(t.form _ _ _).mp ((d.2.2 de dx _).mp ((t.form _ _ _).mpr l))⟩

theorem factor_transpose (s : Start Q e f o) (v : Agree K (Projective.form Q e true)) :
    Exchangeable K := by
  have p := s.1.spine
  refine (exchangeable_agree v).mpr ⟨Twin Q e f,twin_total p,?_,?_⟩
  · intro x
    obtain ⟨_,g⟩ := twin_total p x
    exact ⟨_,g.reverse p⟩
  exact fun r t => twin_form_flip p ((commute_abelian p).mp s.2.1) r t true

theorem transport_labels (v : Agree K L) :
    Transport K S ↔ Transport L S :=
  ⟨fun m => ⟨m.1,m.2.1,fun a b z =>
    (v _ _ _).symm.trans ((m.2.2 a b z).trans (v _ _ _))⟩,
    fun m => ⟨m.1,m.2.1,fun a b z =>
    (v _ _ _).trans ((m.2.2 a b z).trans (v _ _ _).symm)⟩⟩

theorem factor_contact (s : Start Q e f o) (v : Agree K (Projective.form Q e true)) :
    Equivalent Q (Touches K o) := by
  have p := s.1.spine
  have edge {x y : X} : Q x y ↔ K x y o := by
    obtain ⟨_,_,h,_⟩ := form_value p true x y
    exact ⟨fun k => (v _ _ _).mpr ((contact_level p s.from_contact h).mp k ▸ h),
      fun k => (contact_level p s.from_contact ((v _ _ _).mp k)).mpr rfl⟩
  exact fun _ _ => ⟨fun k => .inl (edge.mp k),
    fun h => h.elim edge.mpr (fun k => p.symmetric (edge.mpr k))⟩

#print axioms FactorDatum
#print axioms FactorDatum.start
#print axioms factor_transpose
#print axioms transport_labels
#print axioms factor_contact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
