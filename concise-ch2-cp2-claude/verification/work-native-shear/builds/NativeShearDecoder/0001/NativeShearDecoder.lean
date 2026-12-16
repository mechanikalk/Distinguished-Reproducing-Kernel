import NativeShearMetric

/-! Reconstruct the labelled comparison from one complete compact reading without choosing a frame or a particular stable comparison relation. -/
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

def FromColumn (A : X → X → X → Prop) (x y z : X) :=
  ∃ e f o K, Flow.UnitMark A e ∧ Reconstructs (Flow.Contact A) e f o K ∧ K x y z

theorem start_equiv (s : Start Q e f o) (g : Equivalent Q P) : Start P e f o := by
  have p := spine_under g s.1.spine
  obtain ⟨_,_,hr,_,v,t⟩ := anchor_under g s.from_contact
  exact ⟨weak_sketch_iff.mpr p,
    (commute_iff p).mpr (central_under g ((commute_iff s.1.spine).mp s.2.1)),
    (contact_iff p).mpr ⟨_,_,hr,v,t⟩⟩

theorem Reconstructs.under (h : Reconstructs Q e f o K) (g : Equivalent Q P) :
    Reconstructs P e f o K := by
  obtain ⟨s,l⟩ := direct_dual.mp h
  exact direct_dual.mpr ⟨start_equiv s g,fun x y z => (l x y z).trans (g.dual e true x y z)⟩

theorem Reconstructs.replace (h : Reconstructs Q e f o K) (g : Agree L K) :
    Reconstructs Q e f o L := by
  obtain ⟨s,l⟩ := direct_dual.mp h
  exact direct_dual.mpr ⟨s,fun x y z => (g x y z).trans (l x y z)⟩

theorem column_unit (s : Start Q e f o) (v : OneColumn Q e f A) :
    Equivalent Q (Flow.Contact A) ∧ ∀ u, Flow.UnitMark A u ↔ u=e :=
  Polar.identify s.1.spine s.from_contact ((commute_abelian s.1.spine).mp s.2.1)
    ((columns_channel s).mp v)

theorem from_column (h : Reconstructs Q e f o K) (v : OneColumn Q e f A) :
    Agree (FromColumn A) K := by
  obtain ⟨g,m⟩ := column_unit (direct_dual.mp h).1 v
  have j := h.under g
  intro x y z
  constructor
  · rintro ⟨u,i,w,L,t,r,k⟩
    obtain rfl := (m u).mp t
    exact ((r.unique j).2.1 x y z).mp k
  exact fun k => ⟨e,f,o,K,(m e).mpr rfl,j,k⟩

#print axioms FromColumn
#print axioms start_equiv
#print axioms Reconstructs.under
#print axioms Reconstructs.replace
#print axioms column_unit
#print axioms from_column
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
