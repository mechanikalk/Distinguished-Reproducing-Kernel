import ReturnPolarityBase

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}


variable (g : gr_base Q e o M) (p : po_map Q o)
include g p

theorem po_read (yz : po_neg Q o y z) : po_flip Q o x y ↔ Q x z :=
  rb_hit g.1 p.1 yz x

theorem po_sym : ∀ x y, po_flip Q o x y → po_flip Q o y x := by
  rintro x y ⟨v,yv,xv⟩
  obtain ⟨u,xu⟩ := p.1.1.1 x
  exact ⟨u,xu,(p.1.2.2 (p.2 yv) xu).mp (g.1 _ _ xv)⟩

theorem po_org : Origin (po_flip Q o) x ↔ Origin Q x := by
  constructor
  · intro h y xy
    obtain ⟨t,yt⟩ := p.1.1.1 y
    exact h t ((po_read g p (p.2 yt)).mpr xy)
  rintro h y ⟨z,_,xz⟩
  exact h z xz

theorem po_ray : Radial (po_flip Q o) x y ↔ Radial Q x y := by
  apply or_congr Iff.rfl
  apply not_congr
  constructor
  · rintro ⟨z,xz,yz⟩
    obtain ⟨t,zt⟩ := p.1.1.1 z
    exact ⟨t,(po_read g p zt).mp xz,(po_read g p zt).mp yz⟩
  rintro ⟨t,xt,yt⟩
  obtain ⟨z,tz⟩ := p.1.1.1 t
  exact ⟨z,⟨t,p.2 tz,xt⟩,t,p.2 tz,yt⟩

theorem po_rows : SameRow (po_flip Q o) x y ↔ SameRow Q x y := by
  constructor
  · intro r z
    obtain ⟨t,zt⟩ := p.1.1.1 z
    exact (po_read g p (p.2 zt)).symm.trans
      ((r t).trans (po_read g p (p.2 zt)))
  intro r z
  obtain ⟨t,zt⟩ := p.1.1.1 z
  exact (po_read g p zt).trans ((r t).trans (po_read g p zt).symm)

theorem po_ali : Aligned (po_flip Q o) x y ↔ Aligned Q x y :=
  exists_congr fun _ => and_congr (po_ray g p) (po_rows g p)

/-- Any radial column has an opposite that is itself radial. Its
    original name may be repeated elsewhere. -/
theorem po_radial (rx : Radial Q k x) : ∃ y, po_neg Q o x y ∧ Radial Q k y := by
  obtain ⟨u,xu⟩ := p.1.1.1 x
  obtain ⟨y,ry,s⟩ := (p.1.1.2.2 xu k).mp ⟨x,rx,fun _ => Iff.rfl⟩
  obtain ⟨z,t⟩ := (uf_addition g).reversible.total x y
  have zero : Origin Q z := by
    intro a za
    have na : ¬ Origin Q a := fun h => h z (g.1 _ _ za)
    have row := (uf_addition g).reversible.compatible na ident (fun k _ => s k) t xu
    exact (gr_origin g).1 a ((row a (.inl rfl)).mp za)
  exact ⟨y,((uf_classify g z).1.mp zero) ▸ t,ry⟩

theorem po_same : Same (po_flip Q o) k x y ↔ Same Q k x y := by
  constructor
  · intro r z rz
    obtain ⟨t,zt,rt⟩ := po_radial g p rz
    exact (po_read g p (p.2 zt)).symm.trans
      ((r t ((po_ray g p).mpr rt)).trans (po_read g p (p.2 zt)))
  intro r z rz
  obtain ⟨t,zt,rt⟩ := po_radial g p ((po_ray g p).mp rz)
  exact (po_read g p zt).trans ((r t rt).trans (po_read g p zt).symm)

theorem po_quiet : sx_quiet (po_flip Q o) k x ↔ sx_quiet Q k x := by
  constructor
  · intro r z rz xz
    obtain ⟨t,zt,rt⟩ := po_radial g p rz
    exact r t ((po_ray g p).mpr rt) ⟨z,p.2 zt,xz⟩
  intro r z rz xz
  obtain ⟨t,zt,rt⟩ := po_radial g p ((po_ray g p).mp rz)
  exact r t rt ((po_read g p zt).mp xz)

#print axioms po_read
#print axioms po_sym
#print axioms po_org
#print axioms po_ray
#print axioms po_rows
#print axioms po_ali
#print axioms po_radial
#print axioms po_same
#print axioms po_quiet
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
