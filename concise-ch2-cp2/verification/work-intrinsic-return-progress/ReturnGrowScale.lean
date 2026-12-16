import ReturnGrowHistory
import ReturnGrowDilateLift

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


variable {U V : X → X → Prop}

/-- All the tests before growth hold for any paired change of scale. -/
theorem gr_scaled (g : gr_return Q e o M) (d : sc_pair Q U V) (ea : U e a) :
    gr_base Q a o (Chain (Reverse V) (Chain M U)) := by
  have h := gr_exact.mp g
  obtain ⟨ao,loc,turn⟩ := gr_dilate_change h d ea
  have step := gr_dilate_shift h d ea
  obtain ⟨f,nf,af⟩ := ge_quiet (ex_live_e h.1 step) ao loc
  obtain ⟨y,D,p,fy,al,c⟩ := turn f
  refine ⟨h.1,step,loc,?_,f,y,D,nf,af,p,fy,al,c⟩
  intro u
  obtain ⟨v,T,t,uv,av,_⟩ := turn u
  exact ⟨v,T,t,uv,av⟩

/-- On a paired rescaling the two readings U(e) and V(b) coincide.
    The scale b is the unit exactly when each axial starting position
    eventually gains a row. A wrong scale gives a positive fixed witness. -/
theorem gr_scale (g : gr_return Q e o M) (d : sc_pair Q U V) (ea : U e a) (ba : V b a) :
    let N := Chain (Reverse V) (Chain M U)
    (b=e ↔ ∀ x, Radial Q a x → ∃ n z, gr_past Q N x (n+1) z ∧ ¬ gr_past Q N x n z) ∧
    (b≠e ↔ ∃ x, Radial Q a x ∧ N x x) ∧
    (b=e ↔ Bridge Q Q U) ∧
    (b=e ↔ ∃ i T, gr_return Q a i T) ∧
    (b=e ∨ ∃ x, Radial Q a x ∧ N x x) := by
  have h := gr_exact.mp g
  have k := gr_scaled g d ea
  have norm := (gr_dilate_norm h d ea ba).symm
  have all := gr_dilate_exact h d ea
  have same := norm.trans all.1
  have ok := (same.trans all.2.2.2.1).trans gr_exact.symm
  refine ⟨ok.trans (gr_eventual k),?_,same.trans all.2.1,?_,?_⟩
  · apply Iff.trans _ (gr_freeze k)
    exact ⟨fun no r => no (ok.mpr r),fun no eq => no (ok.mp eq)⟩
  · exact norm.trans (exists_congr fun _ => exists_congr fun _ => gr_exact.symm)
  exact (gr_alternative k).elim Or.inr fun r => Or.inl (ok.mpr (gr_exact.mpr r))

/-- Every return admits an incorrect rescaling. It passes every
    pre-growth test yet traps the entire history of some axial point.
    Changing the origin and displacement cannot rescue that mark. -/
theorem gr_trap (g : gr_return Q e o M) :
    ∃ a N, Radial Q e a ∧ a≠e ∧ a≠o ∧ gr_base Q a o N ∧
      (∃ x, Radial Q a x ∧ N x x ∧ ∀ n y, gr_path N x n y → SameRow Q x y) ∧
      ¬ ∃ i T, gr_return Q a i T := by
  have h := gr_exact.mp g
  obtain ⟨U,V,a,b,d,ea,ba,_,ne,_⟩ := gr_dilate_lift h
  have k := gr_scaled g d ea
  obtain ⟨_,fail,_,r,_⟩ := gr_scale g d ea ba
  obtain ⟨x,rx,xx⟩ := fail.mp ne
  have l := ex_live_e h.1 (ex_shift_of h.2.1)
  have ax := ge_aligned l (ex_projections h).2.2.2.1 h.2.2.1 (d.1.aligned ea)
  have bad := fun p => ne (r.mpr p)
  have ae : a≠e := by
    intro eq
    subst a
    exact bad ⟨_,_,g⟩
  exact ⟨_,_,ax,ae,(gr_dilate_change h d ea).1,k,⟨x,rx,xx,fun _ _ => gr_stuck k xx⟩,bad⟩

#print axioms gr_scaled
#print axioms gr_scale
#print axioms gr_trap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
