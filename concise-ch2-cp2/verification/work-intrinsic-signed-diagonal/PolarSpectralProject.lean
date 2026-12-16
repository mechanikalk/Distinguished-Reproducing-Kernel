import RowsEntry

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PolarSpectral
open Seed Direction Generation Continuity AreaLaw
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Radial Plus Times Grid Origin)
open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open PencilMoves (product_axis zero_axis)
open Release RayCycle RowsTurn
open NativeIncidenceDiagram (Area)

variable {X : Type} {K : X → X → X → Prop} {e f o : X}
variable {D H T : X → X → Prop}
variable {Q : X → X → Prop} {a b c d i j k t u v w x y z : X}
variable {r s m n l g : X}

/-- The component of x on the ray u along v, expressed entirely
    through the recovered dilation and addition relations. -/
def polar_spectral_project (Q : X → X → Prop) (e u v x y : X) : Prop :=
  ∃ a b z, ProjectiveScale Q e a u y ∧ ProjectiveScale Q e b v z ∧ IntrinsicSum Q y z x

theorem polar_spectral_swap (p : Spine Q e f o) (s : IntrinsicSum Q x y z) :
    IntrinsicSum Q y x z := by
  obtain ⟨_,_,_,_,_,_,gx,gy,a,b,gz⟩ := (p.incidence.intrinsic_sum p.moves _ _ _).mpr s
  have op := Seed.moves p.incidence p.moves
  exact (p.incidence.intrinsic_sum p.moves _ _ _).mp
    ⟨_,_,_,_,_,_,gy,gx,op.commute p.origin a,op.commute p.origin b,gz⟩

theorem polar_spectral_equal_grid (p : Spine Q e f o) (gx : Grid Q e f a b x)
    (sy : ProjectiveScale Q e i x y) (sz : ProjectiveScale Q e i x z) :
    ∃ c d, Grid Q e f c d y ∧ Grid Q e f c d z := by
  obtain ⟨_,_,ia,ib,gy⟩ := scaled_axes p gx sy
  obtain ⟨_,_,ia',ib',gz⟩ := scaled_axes p gx sz
  obtain rfl := p.incidence.rays.single ia ia'
  obtain rfl := p.incidence.rays.single ib ib'
  exact ⟨_,_,gy,gz⟩

theorem polar_spectral_zero (p : Spine Q e f o) (x : X) : ProjectiveScale Q e o x o := by
  obtain ⟨_,_,gx⟩ := p.cover x
  have ro : Radial Q e o := zero_axis p.origin
  exact (p.incidence.projective_scale p.moves _ _ _).mpr
    ⟨ro,_,_,_,_,gx,p.times_zero_left gx.1,p.times_zero_left gx.2.1,p.row_zero ro⟩

theorem polar_spectral_range (p : Spine Q e f o) (s : ProjectiveScale Q e a u x) (v : X) :
    polar_spectral_project Q e u v x x ∧ polar_spectral_project Q e v u x o :=
  ⟨⟨_,o,o,s,polar_spectral_zero p v,((sum_laws p).reversible.zero p.origin x).2⟩,
   ⟨o,_,x,polar_spectral_zero p v,s,((sum_laws p).reversible.zero p.origin x).1⟩⟩

theorem polar_spectral_idem (p : Spine Q e f o) (px : polar_spectral_project Q e u v x y) :
    polar_spectral_project Q e u v y y ∧ polar_spectral_project Q e v u y o := by
  obtain ⟨_,_,_,sy,_⟩ := px
  exact polar_spectral_range p sy v

theorem polar_spectral_fix (p : Spine Q e f o) (u v : X) :
    polar_spectral_project Q e u v u u ∧ polar_spectral_project Q e v u u o := by
  obtain ⟨_,_,gu⟩ := p.cover u
  exact polar_spectral_range p (a:=e) ((p.incidence.projective_scale p.moves _ _ _).mpr
    ⟨.inl rfl,_,_,_,_,gu,p.unit_left gu.1,p.unit_left gu.2.1,gu⟩) v

#print axioms polar_spectral_project
#print axioms polar_spectral_swap
#print axioms polar_spectral_equal_grid
#print axioms polar_spectral_zero
#print axioms polar_spectral_range
#print axioms polar_spectral_idem
#print axioms polar_spectral_fix
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PolarSpectral
