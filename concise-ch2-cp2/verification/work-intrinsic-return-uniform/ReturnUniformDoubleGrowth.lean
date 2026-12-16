import ReturnUniformDoubleClock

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

open NativeIncidencePlane (Numeral)
variable {n m' : Nat}

/-- A reached row first enters the history on its own step. -/
theorem uf_double_history (h : ex_joint Q e o M) (d : sc_pair Q U V)
    (ea : U e a) (ba : V b a) (ee : Projective.plus Q e e e b)
    (r : gr_path (Chain (Reverse V) (Chain M U)) o n y) :
    gr_past Q (Chain (Reverse V) (Chain M U)) o m' y ↔ n ≤ m' := by
  constructor
  · rintro ⟨i,u,le,p,s⟩
    exact (uf_double_clock h d ea ba ee p r).mp s ▸ le
  exact fun le => ⟨n,y,le,r,fun _ => Iff.rfl⟩

theorem uf_double_grows (h : ex_joint Q e o M) (d : sc_pair Q U V)
    (ea : U e a) (ba : V b a) (ee : Projective.plus Q e e e b) :
    let N := Chain (Reverse V) (Chain M U)
    ∀ n, ∃ z, gr_past Q N o (n+1) z ∧ ¬ gr_past Q N o n z := by
  intro N i
  obtain ⟨y,p⟩ := gr_total_path (gr_scaled (gr_exact.mpr h) d ea) o (i+1)
  exact ⟨y,(uf_double_history h d ea ba ee p).mpr (Nat.le_refl _),
    fun r => Nat.not_succ_le_self i ((uf_double_history h d ea ba ee p).mp r)⟩

/-- Monitoring from the origin cannot test for
    a calibration error. Even infinite growth and separation of all
    elapsed indices there coexist with complete arrest on the axis. -/
theorem uf_double_bad (g : gr_return Q e o M) :
    ∃ a N, Radial Q e a ∧ a≠e ∧ a≠o ∧ gr_base Q a o N ∧
      (∀ n, ∃ z, gr_past Q N o (n+1) z ∧ ¬ gr_past Q N o n z) ∧
      (∀ i j x y, gr_path N o i x → gr_path N o j y → (SameRow Q x y ↔ i=j)) ∧
      (∃ x, Radial Q a x ∧ N x x ∧ ∀ n y, gr_path N x n y → SameRow Q x y) ∧
      ¬ ∃ i T, gr_return Q a i T := by
  have h := gr_exact.mp g
  obtain ⟨U,V,a,b,d,ea,ba,ee,ne,x,rx,xx⟩ := gr_dilate_lift h
  have k := gr_scaled g d ea
  have ax := (gr_dilate_ray h d ea a).mp (.inl rfl)
  have bad := fun p => ne ((gr_scale g d ea ba).2.2.2.1.mpr p)
  have ae : a≠e := by
    intro eq
    subst a
    exact bad ⟨_,_,g⟩
  exact ⟨_,_,ax,ae,(gr_dilate_change h d ea).1,k,uf_double_grows h d ea ba ee,
    fun _ _ _ _ => uf_double_clock h d ea ba ee,⟨x,rx,xx,fun _ _ => gr_stuck k xx⟩,bad⟩

#print axioms uf_double_history
#print axioms uf_double_grows
#print axioms uf_double_bad
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
