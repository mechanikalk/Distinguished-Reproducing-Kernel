import NativeRelationalFrameSolution

/-! Bridge to the supported solution. Coverage and settling enter after the two projective reconstructions. -/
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

theorem exact_table : ClosedDrawing K ↔
    ∃ e f i b, let Q := TableEdges K
      SupportedRelationalFrame Q e f i ∧ Sweep Q e ∧ Agree K (Dual Q e b) := by
  apply ProjectiveBalance.exact_table.trans
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr (supported_projectiveBalance.symm.trans supported_relationalFrame) Iff.rfl

theorem Responds.solution (h : Responds K e f o) (v : Projected K e f o A) :
    let J := Walk K e f o
    let Q := FlagPlane (KernelEdges J) e f
    let p := h.datum.spine
    Cover Q (east p) → Settled Q (east p) →
    Calculates K e f o A ∧ Agree J (Reconstitute A) ∧
    ClosedDrawing (Table J (Flag.point (Q:=KernelEdges J) (e:=e) (f:=f))) ∧
    (∃ L, Polar.Closure J L e f o ∧
      ClosedDrawing (Table L (Flag.point (Q:=KernelEdges J) (e:=e) (f:=f)))) ∧
    (∀ j, Generator Q (east p) j ↔ SupportedRelationalFrame Q (east p) (north p) j) ∧
    (∀ j, Generator Q (east p) j → RelationalFrameReport Q (east p) (north p) j) := by
  intro J Q p cov s
  obtain ⟨L,c,_⟩ := whole_pair.mp (fixed_iff.mp (fixed_datum.mpr h.datum))
  obtain ⟨j,l,g,_⟩ := (closure_iff.mp c).solution cov s
  exact ⟨(h.decode v).1,(h.decode v).2.1,j,⟨_,c,l⟩,
    fun i => (g i).trans (supported_polarTransport.symm.trans supported_relationalFrame),
    fun i t => relationalFrame_report (supported_polarTransport.mpr ((g i).mp t))⟩

theorem closed_solution (h : ClosedDrawing K) :
    ∃ e f o b, let Q := TableEdges K
      Normalized Q e f o ∧ AreaReplay Q e b K ∧
      (∃ J L, (Agree J K ∨ Agree L K) ∧ Polar.Closure J L e f o ∧
        Generates J e f o ∧ Maximal J ∧ Minimal (Residue J) ∧ Agree J (RestoreLabels (Residue J)) ∧
        ∀ A, Projected J e f o A → Calculates J e f o A ∧ Agree J (Reconstitute A)) ∧
      (∃ j l, Opposite Q e f j l ∧ j≠l ∧ ∀ x, SupportedRelationalFrame Q e f x ↔ x=j ∨ x=l) ∧
      (∀ j, Generator Q e j ↔ SupportedRelationalFrame Q e f j) ∧
      (∀ j, Generator Q e j → RelationalFrameReport Q e f j) := by
  obtain ⟨e,f,o,b,n,a,⟨J,L,r,c,_⟩,⟨j,l,v,d,t⟩,g,_⟩ := Reproduction.closed_solution h
  have m := fixed_datum.mpr (closure_iff.mp c).1
  have mx : Maximal J := maximal_iff.mpr ⟨_,_,_,m⟩
  have u := fixed_datum.mp m
  refine ⟨e,f,o,b,n,a,⟨J,L,r,c,generates_iff.mpr u,mx,mx.1.minimum,(residue_return u).2,?_⟩,
    ⟨j,l,v,d,fun x => supported_relationalFrame.symm.trans (supported_tableResponse.trans (t x))⟩,
    fun x => (g x).trans (supported_tableResponse.symm.trans supported_relationalFrame),
    fun i h => relationalFrame_report (supported_tableResponse.mpr ((g i).mp h))⟩
  intro A w
  have j := m.stable.arithmetic w
  exact ⟨j.1,j.2.2.2.mpr m⟩

#print axioms exact_table
#print axioms Responds.solution
#print axioms closed_solution
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational
