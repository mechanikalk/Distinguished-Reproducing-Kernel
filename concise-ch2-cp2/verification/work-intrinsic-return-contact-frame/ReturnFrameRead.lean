import ReturnFrameNeg

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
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
variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}

variable (g : cf_seed Q e o M) (p : po_map Q o)
include g p

theorem cf_read (yz : po_neg Q o y z) : po_flip Q o x y ↔ Q x z :=
  rb_hit g.1 p.1 yz x

theorem cf_sym : ∀ x y, po_flip Q o x y → po_flip Q o y x := by
  rintro x y ⟨v,yv,xv⟩
  obtain ⟨u,xu⟩ := p.1.1.1 x
  exact ⟨u,xu,(p.1.2.2 (p.2 yv) xu).mp (g.1 _ _ xv)⟩

theorem cf_org : Origin (po_flip Q o) x ↔ Origin Q x := by
  constructor
  · intro h y xy
    obtain ⟨t,yt⟩ := p.1.1.1 y
    exact h t ((cf_read g p (p.2 yt)).mpr xy)
  rintro h y ⟨z,_,xz⟩
  exact h z xz

theorem cf_ray : Radial (po_flip Q o) x y ↔ Radial Q x y := by
  apply or_congr Iff.rfl
  apply not_congr
  constructor
  · rintro ⟨z,xz,yz⟩
    obtain ⟨t,zt⟩ := p.1.1.1 z
    exact ⟨t,(cf_read g p zt).mp xz,(cf_read g p zt).mp yz⟩
  rintro ⟨t,xt,yt⟩
  obtain ⟨z,tz⟩ := p.1.1.1 t
  exact ⟨z,⟨t,p.2 tz,xt⟩,t,p.2 tz,yt⟩

theorem cf_rows : SameRow (po_flip Q o) x y ↔ SameRow Q x y := by
  constructor
  · intro r z
    obtain ⟨t,zt⟩ := p.1.1.1 z
    exact (cf_read g p (p.2 zt)).symm.trans
      ((r t).trans (cf_read g p (p.2 zt)))
  intro r z
  obtain ⟨t,zt⟩ := p.1.1.1 z
  exact (cf_read g p zt).trans ((r t).trans (cf_read g p zt).symm)

theorem cf_ali : Aligned (po_flip Q o) x y ↔ Aligned Q x y :=
  exists_congr fun _ => and_congr (cf_ray g p) (cf_rows g p)

/-- Any radial column has an opposite that is itself radial. Its
    original name may be repeated elsewhere. -/
theorem cf_radial (rx : Radial Q k x) : ∃ y, po_neg Q o x y ∧ Radial Q k y := by
  obtain ⟨u,xu⟩ := p.1.1.1 x
  obtain ⟨y,ry,s⟩ := (p.1.1.2.2 xu k).mp ⟨x,rx,fun _ => Iff.rfl⟩
  obtain ⟨z,t⟩ := (cf_addition g).reversible.total x y
  have zero : Origin Q z := by
    intro a za
    have na : ¬ Origin Q a := fun h => h z (g.1 _ _ za)
    have row := (cf_addition g).reversible.compatible na ident (fun k _ => s k) t xu
    exact (cf_empty g).1 a ((row a (.inl rfl)).mp za)
  exact ⟨y,((cf_classify g z).1.mp zero) ▸ t,ry⟩

theorem cf_same : Same (po_flip Q o) k x y ↔ Same Q k x y := by
  constructor
  · intro r z rz
    obtain ⟨t,zt,rt⟩ := cf_radial g p rz
    exact (cf_read g p (p.2 zt)).symm.trans
      ((r t ((cf_ray g p).mpr rt)).trans (cf_read g p (p.2 zt)))
  intro r z rz
  obtain ⟨t,zt,rt⟩ := cf_radial g p ((cf_ray g p).mp rz)
  exact (cf_read g p zt).trans ((r t rt).trans (cf_read g p zt).symm)

theorem cf_quiet : sx_quiet (po_flip Q o) k x ↔ sx_quiet Q k x := by
  constructor
  · intro r z rz xz
    obtain ⟨t,zt,rt⟩ := cf_radial g p rz
    exact r t ((cf_ray g p).mpr rt) ⟨z,p.2 zt,xz⟩
  intro r z rz xz
  obtain ⟨t,zt,rt⟩ := cf_radial g p ((cf_ray g p).mp rz)
  exact r t rt ((cf_read g p zt).mp xz)

#print axioms cf_read
#print axioms cf_sym
#print axioms cf_org
#print axioms cf_ray
#print axioms cf_rows
#print axioms cf_ali
#print axioms cf_radial
#print axioms cf_same
#print axioms cf_quiet
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
