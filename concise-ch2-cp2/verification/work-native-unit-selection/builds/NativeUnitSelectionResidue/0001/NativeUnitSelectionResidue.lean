import NativeUnitSelectionOrigin

/-! Simultaneous relabelling of all three arguments of a table. The least incidence-preserving table singles out the unit exactly. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection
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

def Reindexes (K : X → X → X → Prop) (D : X → X → Prop) :=
  ∀ {x y z u v w}, D x u → D y v → D z w → (K x y z ↔ K u v w)

def Fixes (D : X → X → Prop) (e : X) := ∀ w, D e w → w=e

theorem row_fixed (g : Bridge Q Q D) (h : Reindexes K D)
    (r : ∀ x z, ConstantRow K x z ↔ x=o ∧ z=e) : Fixes D e := by
  intro w ew
  obtain ⟨u,t⟩ := g.left o
  apply ((r u w).mp ?_).2
  intro v
  obtain ⟨y,a⟩ := g.right v
  exact (h t a ew).mp ((r _ _).mpr ⟨rfl,rfl⟩ y)

theorem residue_fixes (d : Datum K e f o) (g : Bridge (KernelEdges K) (KernelEdges K) D) :
    Reindexes (Residue K) D ↔ Fixes D e := by
  constructor
  · intro h
    exact row_fixed (o:=o) g h (fun x z =>
      (residue_rows K x z).symm.trans (contains_row d (L:=K) (fun _ _ _ => id)
        (fun _ _ => Iff.rfl) x z))
  intro h x y z u v w xu yv zw
  have p := d.spine
  have ez : z=e ↔ w=e := by
    refine ⟨fun eq => h w (eq ▸ zw),?_⟩
    intro eq
    obtain ⟨a,ea⟩ := g.left e
    have ee : D e e := h a ea ▸ ea
    exact p.axis (.inl rfl) (g.flip.same_row (p:=z) (q:=e) (x:=e) (eq ▸ zw) ee)
  have atOrigin {a b : X} (s : D a b) : a=o ↔ b=o :=
    ⟨fun eq => p.pin ((g.origin s).mp (eq.symm ▸ p.origin)),
     fun eq => p.pin ((g.origin s).mpr (eq.symm ▸ p.origin))⟩
  exact (residue_formula d x y z).trans ((or_congr
    (and_congr (g.edge xu yv) (atOrigin zw))
    (and_congr (atOrigin xu) ez)).trans (residue_formula d u v w).symm)

theorem fixes_compatible (h : Fits K) :
    ∃ e o, Pointed (KernelEdges K) e ∧ (∀ x z, ConstantRow K x z ↔ x=o ∧ z=e) ∧
      ∀ D, Bridge (KernelEdges K) (KernelEdges K) D →
        (Reindexes K D → Fixes D e) ∧ (Reindexes (Residue K) D ↔ Fixes D e) := by
  obtain ⟨⟨e,f,o,m⟩,s,g⟩ := h.restore
  have d := fixed_datum.mp m
  have r : RealizesTable (KernelEdges K) e f o (RestoreLabels K) := ⟨d,g.reverse⟩
  have rows := contains_row d s g
  refine ⟨e,o,⟨_,_,r.presents⟩,rows,?_⟩
  intro D b
  have c : Bridge (KernelEdges (RestoreLabels K)) (KernelEdges (RestoreLabels K)) D :=
    ⟨b.left,b.right,fun {x y u v} a l =>
      (g x y).trans ((b.edge a l).trans (g u v).symm)⟩
  have j := completion_residue h.restore
  refine ⟨fun t => row_fixed b t rows,Iff.trans ?_ (residue_fixes d c)⟩
  exact ⟨fun t _ _ _ _ _ _ a l k =>
      (j _ _ _).symm.trans ((t a l k).trans (j _ _ _)),
    fun t _ _ _ _ _ _ a l k =>
      (j _ _ _).trans ((t a l k).trans (j _ _ _).symm)⟩

#print axioms Reindexes
#print axioms Fixes
#print axioms row_fixed
#print axioms residue_fixes
#print axioms fixes_compatible
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection
