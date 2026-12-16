import OrderedBase

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Ordered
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
open Release RayCycle RowsTurn PolarCode
open NativeIncidencePlane (Power)

local notation "Sc" => polar_code_carrier Q e
local notation "Rc" => polar_code_carrier (Links K) e
local notation "eqc" => polar_code_eq

variable {C : polar_code_carrier Q e} {A : polar_code_carrier (Links K) e} {D : X → X → Prop}

/-- The actual row is read in the two marked columns. -/
def ordered_geometry_point (p : Spine Q e f o) (x : X) : Sc × Sc :=
  (polar_code_gram p x e,polar_code_gram p x f)

/-- Apply the coded scalar to both columns of the source row.
    All representatives of the resulting row are accepted. -/
def ordered_geometry_action (p : Spine Q e f o) (C : Sc) (x u : X) : Prop :=
  ordered_eq2 (ordered_geometry_point p u) (ordered_scale p C (ordered_geometry_point p x))

theorem ordered_geometry_coordinates (p : Spine Q e f o) :
    let V := ordered_geometry_point p
    (∀ x y, SameRow Q x y ↔ ordered_eq2 (V x) (V y)) ∧
    (∀ U : Sc × Sc, ∃ x, ordered_eq2 (V x) U) ∧
    ∀ x y z, (ordered_h p (V x) (V y)).val z ↔ Projective.pairing Q e x y z := by
  intro V
  exact ⟨polar_code_rows p,fun U => polar_code_onto p U.1 U.2,
    fun x y z => (polar_code_ext.mp (polar_code_formula p x y) z).symm.trans
      (polar_code_gram_read p x y)⟩

theorem ordered_geometry_grid (p : Spine Q e f o) (g : Grid Q e f a b x) :
    (ordered_geometry_point p x).1.val a ∧ (ordered_geometry_point p x).2.val b := by
  obtain ⟨xe,xf⟩ := SymmetryTest.frame_pairings p g
  exact ⟨(polar_code_gram_read p x e).mpr xe,(polar_code_gram_read p x f).mpr xf⟩

/-- The coded graph is exactly the original projective scaling
    relation. The scalar is read only within the proposition. -/
theorem ordered_geometry_scale (p : Spine Q e f o) (ci : C.val i) (x u : X) :
    ordered_geometry_action p C x u ↔ ProjectiveScale Q e i x u := by
  obtain ⟨_,_,gx⟩ := p.cover x
  obtain ⟨xe,xf⟩ := ordered_geometry_grid p gx
  constructor
  · rintro ⟨l,r⟩
    obtain ⟨_,_,gu⟩ := p.cover u
    obtain ⟨ue,uf⟩ := ordered_geometry_grid p gu
    have ia := (polar_code_mul_read p ci xe).mp ((polar_code_ext.mp l _).mp ue)
    have ib := (polar_code_mul_read p ci xf).mp ((polar_code_ext.mp r _).mp uf)
    exact (p.incidence.projective_scale p.moves _ _ _).mpr
      ⟨polar_code_radial ci,_,_,_,_,gx,ia,ib,gu⟩
  intro sc
  obtain ⟨_,_,ia,ib,gu⟩ := scaled_axes p gx sc
  obtain ⟨ue,uf⟩ := ordered_geometry_grid p gu
  exact ⟨⟨_,ue,(polar_code_mul_read p ci xe).mpr ia⟩,⟨_,uf,(polar_code_mul_read p ci xf).mpr ib⟩⟩

theorem ordered_geometry_total (p : Spine Q e f o) (C : Sc) (x : X) :
    ∃ u, ordered_geometry_action p C x u := by
  obtain ⟨_,ri,ci,_⟩ := C.property
  obtain ⟨u,sc⟩ := scale_full p ri x
  exact ⟨u,(ordered_geometry_scale p ci x u).mpr sc⟩

/-- The first mark reads the scalar itself on the original carrier. -/
theorem ordered_geometry_mark (p : Spine Q e f o) (C : Sc) (i : X) :
    ordered_geometry_action p C e i ↔ C.val i := by
  obtain ⟨j,rj,cj,_⟩ := C.property
  refine (ordered_geometry_scale p cj e i).trans ?_
  constructor
  · intro sc
    exact (p.incidence.rays.single (scaled_value p (.inl rfl) sc) (p.unit_right rj)).symm ▸ cj
  intro ci
  obtain rfl := polar_code_unique ci cj
  obtain ⟨_,m,d⟩ := p.moves.dilations _ rj
  exact ⟨rj,_,_,m,d,d,fun _ => Iff.rfl⟩

#print axioms ordered_geometry_point
#print axioms ordered_geometry_action
#print axioms ordered_geometry_coordinates
#print axioms ordered_geometry_grid
#print axioms ordered_geometry_scale
#print axioms ordered_geometry_total
#print axioms ordered_geometry_mark
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Ordered
