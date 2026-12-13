import NativeRelationalFrameRestore
import NativeRelationalFrameResidue

/-! Any subtable keeping incidence can be decoded. The least such subtable also recovers the response directly and retains every paired action. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational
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

theorem contains_row (h : Datum K e f o) (s : Subtable L K)
    (g : Equivalent (KernelEdges K) (KernelEdges L)) (x z : X) :
    ConstantRow L x z ↔ x=o ∧ z=e := by
  refine ⟨fun r => (identified h).2.1 _ _ (fun y => s _ _ _ (r y)),?_⟩
  rintro ⟨rfl,rfl⟩ y
  exact (residue_minimum h s).mp g _ _ _ ((residue_formula h _ _ _).mpr (.inr ⟨rfl,rfl⟩))

theorem subtable_restore (h : Datum K e f o) (s : Subtable L K)
    (g : Equivalent (KernelEdges K) (KernelEdges L)) : Agree K (RestoreLabels L) := by
  have p : RealizesTable (KernelEdges L) e f o K := ⟨h,g.reverse⟩
  intro x y z
  constructor
  · exact fun k => ⟨_,_,(contains_row h s g _ _).mpr ⟨rfl,rfl⟩,(p.restore _ _ _).mp k⟩
  · rintro ⟨u,v,r,t⟩
    obtain ⟨rfl,rfl⟩ := (contains_row h s g u v).mp r
    exact (p.restore _ _ _).mpr t

theorem subtable_unique (h : Datum K e f o) (j : Datum A i k l)
    (s : Subtable L K) (t : Subtable L A)
    (g : Equivalent (KernelEdges K) (KernelEdges L))
    (a : Equivalent (KernelEdges A) (KernelEdges L)) : e=i ∧ o=l ∧ Agree K A := by
  obtain ⟨v,w⟩ := (contains_row j t a _ _).mp ((contains_row h s g _ _).mpr ⟨rfl,rfl⟩)
  exact ⟨w,v,fun x y z => (subtable_restore h s g x y z).trans
    (subtable_restore j t a x y z).symm⟩

theorem residue_action (h : Datum K e f o) (M N : X → X → Prop) :
    Action K o M N ↔ Action (Residue K) o M N := by
  have g := residue_edges K
  refine ⟨fun j => ⟨parallel_under g j.rows,parallel_under g j.cols,j.left,j.right,?_⟩,
    lift_action h g⟩
  intro x y u v mx ny z
  have same : x=o ↔ u=o :=
    ⟨fun t => h.spine.pin ((j.origin mx).mp (t.symm ▸ h.spine.origin)),
    fun t => h.spine.pin ((j.origin mx).mpr (t.symm ▸ h.spine.origin))⟩
  exact (residue_formula h _ _ _).trans ((or_congr (and_congr (j.edge mx ny) Iff.rfl)
    (and_congr same Iff.rfl)).trans (residue_formula h _ _ _).symm)

theorem residue_responds (h : Datum K e f o) : Responds (Residue K) e f o := by
  have g := residue_edges K
  have j : Matches (Residue K) K e f o := ⟨h,g.reverse⟩
  apply j.responds
  intro a ra na
  obtain ⟨_,_,m,t,u⟩ := (datum_frame h).reach a ((g.radial e a).mpr ra)
    (fun z => na ((g.origin _).mp z))
  exact ⟨_,_,(residue_action h _ _).mp m,t,u⟩

theorem residue_return (h : Datum K e f o) :
    Agree K (Walk (Residue K) e f o) ∧ Agree K (RestoreLabels (Residue K)) := by
  have t : Matches (Residue K) K e f o := ⟨h,(residue_edges K).reverse⟩
  exact ⟨fun _ _ _ => (t.response (residue_responds h).1.reach _ _ _).symm,
    subtable_restore h (fun _ _ _ k => k.1) (residue_edges K)⟩

#print axioms contains_row
#print axioms subtable_restore
#print axioms subtable_unique
#print axioms residue_action
#print axioms residue_responds
#print axioms residue_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational
