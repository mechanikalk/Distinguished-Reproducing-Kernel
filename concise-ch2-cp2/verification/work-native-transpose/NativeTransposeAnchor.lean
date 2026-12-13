import NativeTransposeReturn

/-! The inverse of the pivot occurs in the supplied column. Its label indexes a constant row, forcing the contact level. -/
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

theorem origin_reading (p : Spine Q e f o) :
    ∃ a, Radial Q e a ∧ IntrinsicSum Q a e o ∧ Dual Q e true a e o := by
  have m := Seed.moves p.incidence p.moves
  obtain ⟨a,g⟩ := m.solve p.origin (.inl rfl) (zero_axis p.origin)
  have v := (p.incidence.projective_plus p.moves _ _ _).mpr (m.commute p.origin g)
  have t := (p.incidence.projective_times p.moves _ _ _).mpr
    (p.times_zero_left (zero_axis p.origin))
  exact ⟨_,v.1,v.2.2.2,_,p.unit_form g,o,t,t⟩

variable (h : ReturnsCells K e f o)
include h

theorem ReturnsCells.anchor : Anchor (KernelEdges K) e := by
  obtain ⟨a,r,s,k⟩ := origin_reading h.spine
  obtain ⟨_,w⟩ := h.constant
  exact ⟨_,_,h.origin,r,s,_,_,(h.pivot _ _).mpr k,w⟩

theorem ReturnsCells.row (x z : X) : ConstantRow K x z ↔ x=o ∧ z=e := by
  constructor
  · exact fun k => (compact_row h.spine h.anchor _ _).mp (fun y => h.sound _ _ _ (k y))
  rintro ⟨rfl,rfl⟩ y
  exact (h.flat _ _ _).mp ((h.pivot _ _).mpr (compact_at_origin h.spine _).1)

theorem ReturnsCells.edge (x y : X) : KernelEdges K x y ↔ K x y o := by
  refine ⟨?_,fun k => ⟨_,_,k,(h.row _ _).mpr ⟨rfl,rfl⟩⟩⟩
  rintro ⟨_,_,v,m⟩
  exact ((h.row _ _).mp m).1 ▸ v

theorem ReturnsCells.values (x y : X) :
    (∃ q t, ReadGram (KernelEdges K) e f o (NearForm (KernelEdges K) e f o) x y q t ∧
      ∀ u v, ReadGram (KernelEdges K) e f o (NearForm (KernelEdges K) e f o) x y u v → u=q ∧ v=t) ∧
    ((∃ q t, ReadGram (KernelEdges K) e f o (FarForm (KernelEdges K) e f o) x y q t) ↔
      FreePair (KernelEdges K) x y) := by
  have p := h.spine
  have a := h.anchor
  obtain ⟨q,t,m,u⟩ := metric_value p a x y
  have n := read_gram p a (near_form p) x y
  exact ⟨⟨q,t,(n q t).mpr m,fun b c k => u b c ((n b c).mp k)⟩,
    (exists_congr fun b => exists_congr fun c => read_gram p a (far_form p) x y b c).trans
      ((projection_domains p a false x y).1.trans (signed_domains p a x y).2)⟩

#print axioms origin_reading
#print axioms ReturnsCells.anchor
#print axioms ReturnsCells.row
#print axioms ReturnsCells.edge
#print axioms ReturnsCells.values
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
