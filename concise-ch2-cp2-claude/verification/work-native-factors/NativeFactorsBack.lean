import NativeFactorsFlip
import NativeFactorsLocate

/-! Every recovered projective form supplies the column and motion tests. The reverse direction transports all marked data through equivalence of contacts. -/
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

theorem factor_along (s : Start Q e f o) (v : Agree K (Projective.form Q e true)) :
    AlongTable Q e f K := by
  have p := s.1.spine
  have c : Abelian Q e f := (commute_abelian p).mp s.2.1
  have k := chart_dual s
  have toK {S} (m : Transport (ChartVolume Q e f o) S) : Transport K S :=
    (transport_labels v).mpr (((first_motions p s.from_contact c k).1 S).mp m)
  obtain ⟨⟨_,m,r,t,l⟩,moved⟩ := along_direct p s.from_contact c true k
  refine ⟨⟨_,toK m,r,t,l⟩,?_⟩
  intro x
  obtain ⟨_,_,d,j,u,w⟩ := moved x
  exact ⟨_,_,toK d,j,u,w⟩

theorem avoid_along (p : Spine Q e f o) (m : AlongTable Q e f K)
    (all : ∀ S, Transport K S → Bridge Q Q S) : Avoids Q f o K := by
  intro x
  obtain ⟨S,y,d,r,t,_⟩ := m.2 x
  have j : Transport K (Reverse S) := ⟨d.2.1,d.1,fun a b z => (d.2.2 a b z).symm⟩
  exact ⟨_,j,fun _ _ k _ h w => p.origin _ (((p.low _).mp t _ k).mpr
    (((all S d).edge r h).mp w))⟩

theorem factor_of_form (s : Start (Touches K o) e f o)
    (v : Agree K (Projective.form (Touches K o) e true)) : FactorDatum K e f o := by
  have p := s.1.spine
  have t := factor_along s v
  have all (S) (m : Transport K S) := Transport.touches m o
  have eq : Agree K (DrawFactor (Touches K o) e f o) :=
    fun x y z => (v _ _ _).trans (drawn_form p x y z).symm
  have c := column_test p s.from_contact
  refine ⟨⟨⟨fun _ _ k => (p.origin _ k).elim,trades_of_swap all t.1,avoid_along p t all,
    ?_,?_,?_,fun _ _ => eq _ _ _⟩,eq⟩,factor_transpose s v⟩
  · intro x y z l r k
    have g := (eq _ _ _).mp l
    have j := (eq _ _ _).mp r
    have row := locate_column p g j k
    exact ⟨row,p.thin row,fun a => c.2.2.1 x y z a (link a k) g j⟩
  · exact fun x => (exists_congr fun z => eq x e z).mpr (c.1 x)
  exact fun z rz => (exists_congr fun x => eq x e z).mpr (c.2.1 z rz)

theorem factor_iff : FactorDatum K e f o ↔
    Start (Touches K o) e f o ∧ Agree K (Projective.form (Touches K o) e true) :=
  ⟨fun h => ⟨h.start,h.1.form⟩,fun ⟨s,v⟩ => factor_of_form s v⟩

theorem factor_recover (s : Start Q e f o) (v : Agree K (Projective.form Q e true)) :
    FactorDatum K e f o :=
  let g := factor_contact s v
  factor_of_form (start_equiv s g) (fun x y z => (v x y z).trans (g.form e true x y z))

#print axioms factor_along
#print axioms avoid_along
#print axioms factor_of_form
#print axioms factor_iff
#print axioms factor_recover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
