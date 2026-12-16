import ReturnGrowDilateExact
import ReturnGrowDilateFixed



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

/-- Construct the paired meeting over the original type, even if
    names are repeated. Only three individual names are taken back
    from the separated presentation. -/
theorem gr_dilate_lift (h : ex_joint Q e o M) :
    ∃ U V a b, sc_pair Q U V ∧ U e a ∧ V b a ∧
      Projective.plus Q e e e b ∧ b≠e ∧
      ∃ x, Radial Q a x ∧ Chain (Reverse V) (Chain M U) x x := by
  obtain ⟨pin,Y,R,G,E,F,O,g,sep,de,dz,st,_⟩ := ir_iff.mp (ex_reconstruct h)
  have p := (sx_table st).spine
  have s : DistinctAxis R E := fun _ row => sep _ _ row
  have k := ex_transport h g de dz s
  obtain ⟨U,V,A,B,d,ea,ba,ee⟩ := gr_dilate_two st
  obtain ⟨W,rw,T,tw,L,⟨t,l,dt,dl,tl⟩,lw⟩ := gr_dilate_fixed p k d ea ba ee
  obtain ⟨a,da⟩ := g.right A
  obtain ⟨b,db⟩ := g.right B
  obtain ⟨w,dw⟩ := g.right W
  have D := ir_pair g.flip d
  have ua : ir_push (Reverse G) U e a := ⟨E,A,de,da,ea⟩
  have va : ir_push (Reverse G) V b a := ⟨B,A,db,da,ba⟩
  have step := (ir_carry_plus pin s g de de de db).mpr
    ((p.incidence.projective_plus p.moves _ _ _).mpr ee)
  have axis : DistinctAxis Q a := fun r row => pin ((gr_dilate_ray h D ua _).mp r) row
  refine ⟨_,_,a,b,D,ua,va,step,?_,w,ir_carry_push_radial axis g.flip da dw rw,
    t,⟨T,W,dt,dw,tw⟩,l,tl,L,W,dl,dw,lw⟩
  intro eq
  subst b
  have be := sep B E (g.same_row db de)
  have op := Seed.moves p.incidence p.moves
  have re : Radial R E E := .inl rfl
  exact p.unit (op.cancel p.origin (be ▸ ee) (op.plus_zero re p.origin) ▸ p.origin)

/-- Every simultaneous solution admits the weakening at a different
    radial mark with squared norm two. That mark admits no simultaneous
    solution for any proposed origin or displacement. -/
theorem gr_dilate_unrestricted (h : ex_joint Q e o M) :
    ∃ a N, Radial Q e a ∧ a≠e ∧ a≠o ∧ ex_shift Q a o N ∧ ge_axis Q a o ∧
      (∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q a y ∧ ge_cross Q a D D) ∧
      (∃ x, Radial Q a x ∧ N x x) ∧ ¬ tr_step Q a o N ∧ ¬ ∃ i T, ex_joint Q a i T := by
  obtain ⟨U,V,a,b,d,ea,ba,_,ne,fixed⟩ := gr_dilate_lift h
  have impossible := fun r => ne ((gr_dilate_norm h d ea ba).mp r)
  obtain ⟨ao,axis,turn⟩ := gr_dilate_change h d ea
  have ra := (gr_dilate_ray h d ea a).mp (.inl rfl)
  have ae : a≠e := by
    intro eq
    subst a
    exact impossible ⟨o,M,h⟩
  exact ⟨a,_,ra,ae,ao,gr_dilate_shift h d ea,axis,turn,fixed,
    fun step => impossible ⟨o,_,h.1,step,axis,turn⟩,impossible⟩

#print axioms gr_dilate_lift
#print axioms gr_dilate_unrestricted
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
