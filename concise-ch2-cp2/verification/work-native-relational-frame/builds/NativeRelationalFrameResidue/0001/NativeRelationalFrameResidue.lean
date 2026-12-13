import NativeRelationalFrameRecognition

/-! Preserve the entries witnessing incidence and the constant rows
certifying their labels. In a datum one incidence forces the full
constant row to remain. No entry in the opposite column is needed. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational
open Seed
open NativeIncidencePlane (Radial)
variable {X : Type} {K L : X → X → X → Prop} {e f o : X}

def Residue (K : X → X → X → Prop) (x y z : X) :=
  K x y z ∧ ((∃ w, ConstantRow K z w) ∨ ConstantRow K x z)

def Subtable (L K : X → X → X → Prop) :=
  ∀ x y z, L x y z → K x y z

theorem Subtable.edges (s : Subtable L K) (x y : X) :
    KernelEdges L x y → KernelEdges K x y :=
  fun ⟨z,w,k,r⟩ => ⟨z,w,s x y z k,fun t => s z t w (r t)⟩

theorem residue_rows (K : X → X → X → Prop) (x z : X) :
    ConstantRow K x z ↔ ConstantRow (Residue K) x z :=
  ⟨fun r t => ⟨r t,.inr r⟩,fun r t => (r t).1⟩

theorem residue_edges (K : X → X → X → Prop) :
    Equivalent (KernelEdges K) (KernelEdges (Residue K)) := by
  have sub : Subtable (Residue K) K := fun _ _ _ t => t.1
  exact fun x y => ⟨fun ⟨z,w,k,r⟩ => ⟨z,w,⟨k,.inl ⟨w,r⟩⟩,(residue_rows K z w).mp r⟩,
    sub.edges x y⟩

theorem residue_idempotent (K : X → X → X → Prop) :
    Agree (Residue (Residue K)) (Residue K) := by
  intro x y z
  have g := or_congr (exists_congr fun w => residue_rows K z w) (residue_rows K x z)
  exact ⟨And.left,fun r => ⟨r,g.mp r.2⟩⟩

theorem residue_subset (K : X → X → X → Prop) : Subtable (Residue K) (Extract K) := by
  rintro x y z ⟨k,⟨w,r⟩|r⟩
  · exact ⟨k,z,w,r,.inl rfl⟩
  · exact ⟨k,x,z,r,.inr rfl⟩

variable (d : Datum K e f o)
include d

theorem residue_formula (x y z : X) :
    Residue K x y z ↔ (KernelEdges K x y ∧ z=o) ∨ (x=o ∧ z=e) := by
  have i := identified d
  constructor
  · rintro ⟨k,⟨w,r⟩|r⟩
    · exact .inl ⟨⟨z,w,k,r⟩,(i.2.1 z w r).1⟩
    · exact .inr (i.2.1 x z r)
  · rintro (⟨g,rfl⟩|⟨rfl,rfl⟩)
    · exact ⟨(i.edges x y).mp g,.inl ⟨_,i.1⟩⟩
    · exact ⟨i.1 y,.inr i.1⟩

theorem residue_minimum (s : Subtable L K) :
    Equivalent (KernelEdges K) (KernelEdges L) ↔ Subtable (Residue K) L := by
  refine ⟨fun g => ?_,fun h x y => ⟨fun k => h.edges x y ((residue_edges K x y).mp k),
    s.edges x y⟩⟩
  have lift {x y} (k : KernelEdges K x y) : L x y o ∧ ConstantRow L o e := by
    obtain ⟨z,w,l,r⟩ := (g x y).mp k
    obtain ⟨rfl,rfl⟩ := (identified d).2.1 z w (fun t => s z t w (r t))
    exact ⟨l,r⟩
  intro x y z a
  rcases (residue_formula d x y z).mp a with ⟨k,rfl⟩|⟨rfl,rfl⟩
  · exact (lift k).1
  · obtain ⟨_,_,k⟩ := (datum_frame d).meeting
    exact (lift k).2 y

theorem residue_gap : Extract K e o e ∧ ¬ Residue K e o e := by
  have p := d.spine
  have re : Radial (KernelEdges K) e e := .inl rfl
  have ee := p.unit_left re
  have m := Seed.moves p.incidence p.moves
  have k : K e o e := (datum_fixed d e o e).mpr
    (((datum_sound d).reread e o e).mpr
      ((scan_value p (pair_origin p e) (m.plus_zero re p.origin) ee ee).mpr rfl))
  refine ⟨⟨k,o,e,(identified d).1,.inr rfl⟩,fun a => ?_⟩
  exact p.unit (((residue_formula d e o e).mp a).elim
    (fun h => h.2.symm ▸ p.origin) (fun h => h.1.symm ▸ p.origin))

theorem residue_strict : Subtable (Residue K) (Extract K) ∧ ¬ Subtable (Extract K) (Residue K) :=
  ⟨residue_subset K,fun s => (residue_gap d).2 (s _ _ _ (residue_gap d).1)⟩

#print axioms Residue
#print axioms Subtable
#print axioms Subtable.edges
#print axioms residue_rows
#print axioms residue_edges
#print axioms residue_idempotent
#print axioms residue_subset
#print axioms residue_formula
#print axioms residue_minimum
#print axioms residue_gap
#print axioms residue_strict
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational
