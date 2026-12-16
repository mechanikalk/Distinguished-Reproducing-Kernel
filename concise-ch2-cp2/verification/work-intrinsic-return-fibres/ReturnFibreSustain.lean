import ReturnFibreScore
import ReturnFibreRotate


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

/-- An asymmetric comparison supports indefinite renewal at no worse
    a score. At unequal legs improve. At equal legs rotate. The proof
    examines the given split and never decides existence of a minimum. -/
theorem fr_sustain (r : ReturnsAt K e f o) (asym : ∃ x y a b, K x y a ∧ K y x b ∧ a≠b) :
    fr_progress K e f o := by
  intro x nx y d initial S fs
  obtain ⟨p,anc,_⟩ := geometry r
  obtain ⟨U,finite,read⟩ := fs
  let P := fun A : X → Prop => ∀ a i, fr_path K e f o x a i →
    ∃ z j, fr_path K e f o x z j ∧ NormBelow (Links K) e f j i ∧
      ∀ u, A u → ¬ SameRow (Links K) z u
  have base : P (fun _ => False) := by
    intro a i path
    have ri : Radial (Links K) e i := by
      obtain ⟨_,_,_,_,_,_,_,add⟩ := path
      exact add.1
    exact ⟨a,i,path,norm_refl p ri,fun _ q => q.elim⟩
  have run := finite (fun A => Batch A ∧ P A) ⟨⟨_,fun _ b _ => b,fun _ => Iff.rfl⟩,base⟩ (by
    rintro A b ⟨fa,ih⟩
    have fb := Release.insert b fa
    refine ⟨fb,?_⟩
    intro u i path
    obtain ⟨z,j,h,l,fresh⟩ := ih u i path
    rcases mi_surj_row_dec p z b with row|miss
    · obtain ⟨t,c,k,ox,oz,zx,ck,sum⟩ := h
      rcases axis_split p (product_axes ck).1 (product_axes ck).2 with eq|ne
      · subst k
        have best := (fr_optimum r nx ox).mpr ⟨c,oz,zx,ck⟩
        have heat := (fr_thermal r nx).mp ⟨z,best⟩
        obtain ⟨v,_,leg,free⟩ := fr_burst r asym heat (fun z => nx (p.pin z)) fb
        have g := fr_from_leg r nx leg
        obtain ⟨w,step,_⟩ := (show fr_min K e f o x v from g)
        exact ⟨v,w,step,fr_minimum r nx g step path,free⟩
      obtain ⟨v,m,better,mj,lt⟩ := fr_improve r nx ox oz zx ck sum ne
      obtain ⟨w,n,step,nm,free⟩ := ih v m better
      have nj := norm_trans p anc nm mj
      refine ⟨w,n,step,norm_trans p anc nj l,?_⟩
      rintro a (ha|rfl)
      · exact free a ha
      intro wa
      have wz : SameRow (Links K) w z := fun q => (wa q).trans (row q).symm
      apply r.thin wz
      intro same
      subst w
      obtain rfl := fr_single r step (show fr_path K e f o x z j from ⟨t,c,k,ox,oz,zx,ck,sum⟩)
      exact lt (norm_antisymm p mj nm)
    refine ⟨z,j,h,l,?_⟩
    rintro a (ha|rfl)
    · exact fresh a ha
    exact miss)
  obtain ⟨z,j,h,l,fresh⟩ := run.2 y d initial
  exact ⟨z,j,h,l,fun u su => fresh u ((read u).mp su)⟩

#print axioms fr_sustain
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
