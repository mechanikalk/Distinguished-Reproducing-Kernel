import NativeRoleExpansion

/-! Extra incidence always occurs at the origin label, regardless of the stopping property. -/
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

theorem Expansion.probes (g : Expansion Q K e f o B) : PreservesProbes Q K := by
  intro x y u v same z
  exact (g.2.2.2 x y z).trans
    ((evolve_probes Q e f o B x y u v same z).trans (g.2.2.2 u v z).symm)

theorem Expansion.zero_label (g : Expansion Q K e f o B) (x y : X) : Q x y ↔ K x y o := by
  have p := g.spine
  obtain ⟨h,t,entry,stop,run⟩ := g.path
  obtain ⟨_,M,_,_,m,me,_⟩ := id entry
  refine ⟨fun hit => ?_,fun label => g.2.1 x y ⟨o,e,label,g.unit⟩⟩
  obtain ⟨a,ra,pair,_⟩ := pair_value p x y
  have same := (probe_equal p pair (p.unit_pair ra)).mpr rfl
  have ae : Q a e := by
    obtain ⟨_,rfl,q⟩ := (same Eq (identity_dilation Q)).mp ⟨y,rfl,hit⟩
    exact q
  have move := (slide_hit p g.contact m me ra).mp ae
  exact (g.2.2.2 x y o).mpr ⟨h,t,o,entry,stop,⟨a,M,ra,same,m,me,move⟩,run.zero p⟩

theorem Expansion.edges (g : Expansion Q K e f o B) : Equivalent Q (KernelEdges K) := by
  intro x y
  exact ⟨fun hit => ⟨o,e,(g.zero_label x y).mp hit,g.unit⟩,g.2.1 x y⟩

theorem Expansion.table (g : Expansion Q K e f o B) (t : X) :
    TableReturnTo Q K e f o t ↔ Exhaustion Q e f o t :=
  table_return_iff g.spine g.contact g.edges g.probes

theorem Expansion.unique_return (g : Expansion Q K e f o B) :
    ∃ t, TableReturnTo Q K e f o t ∧ ¬ Origin Q t ∧
      ∀ u, TableReturnTo Q K e f o u → u=t := by
  obtain ⟨t,h⟩ := exhaustion_exists g.spine g.contact
  obtain ⟨_,nz,only⟩ := exhaustion_rigid g.spine g.contact h
  exact ⟨t,(g.table t).mpr h,nz,fun u v => only u ((g.table u).mp v)⟩

#print axioms Expansion.probes
#print axioms Expansion.zero_label
#print axioms Expansion.edges
#print axioms Expansion.table
#print axioms Expansion.unique_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
