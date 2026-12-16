import FoldLevels
import FoldReproduce
import FoldGrowth

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

open NativeIncidencePlane (Times)
open PencilMoves (zero_axis product_axis)
open Fibres ContactsTest Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open EdgeTest Positive ScriptSign ReversalAxis

/-- A nonempty finite batch has an input of maximal rank. -/
theorem hs_retention_max (rank : X → Nat) {S : X → Prop}
    (fs : Batch S) (live : ∃ x, S x) :
    ∃ x, S x ∧ ∀ y, S y → rank y ≤ rank x := by
  obtain ⟨U,fin,eq⟩ := fs
  have cases := fin (fun A => (∀ y, ¬ A y) ∨ ∃ x, A x ∧ ∀ y, A y → rank y ≤ rank x)
    (.inl (fun _ h => h)) (by
      intro A a ih
      right
      rcases ih with empty|⟨x,hx,high⟩
      · refine ⟨a,.inr rfl,?_⟩
        rintro y (hy|rfl)
        · exact (empty y hy).elim
        exact Nat.le_refl _
      rcases Nat.le_total (rank a) (rank x) with le|le
      · refine ⟨x,.inl hx,?_⟩
        rintro y (hy|rfl)
        · exact high y hy
        exact le
      refine ⟨a,.inr rfl,?_⟩
      rintro y (hy|rfl)
      · exact Nat.le_trans (high y hy) le
      exact Nat.le_refl _)
  rcases cases with empty|⟨x,hx,high⟩
  · obtain ⟨a,sa⟩ := live
    exact (empty a ((eq a).mp sa)).elim
  exact ⟨x,(eq x).mpr hx,fun y h => high y ((eq y).mp h)⟩

/-- Strict increase of a rank on diagonal answers suffices for the
    existing finite expansion condition, with literal retention. -/
theorem hs_retention_expands (F : X → X → X) (rank : X → Nat)
    (up : ∀ x, rank x < rank (F x x)) :
    let T := fun x y z => F x y = z
    Expands T T := by
  intro T S fs live
  obtain ⟨x,hx,high⟩ := hs_retention_max rank fs live
  have seen : Growth.Seen T (Growth.Step T S) x x (F x x) :=
    ⟨.inl hx,.inl hx,.inr ⟨x,x,hx,hx,rfl⟩,rfl⟩
  refine ⟨?_,fun _ _ _ sx sy sz =>
    ⟨fun h => ⟨sx,sy,sz,h.2.2.2⟩,fun h => ⟨.inl sx,.inl sy,.inl sz,h.2.2.2⟩⟩,
    x,F x x,hx,fun h => Nat.not_succ_le_self _
      (Nat.le_trans (up x) (high _ h)),seen,seen⟩
  have pairs := script_sign_image (cl_pairs fs fs) (fun p z => T p.1 p.2 z)
    (fun _ _ => ⟨_,rfl⟩) (fun _ _ _ _ a b => Eq.trans (Eq.symm a) b)
  apply Release.reindex (cl_union fs pairs)
  intro z
  exact or_congr Iff.rfl
    ⟨fun ⟨a,b,sa,sb,k⟩ => ⟨(a,b),⟨sa,sb⟩,k⟩,fun ⟨p,c,k⟩ => ⟨_,_,c.1,c.2,k⟩⟩

/-- The contact pattern needed by both the geometric datum and a
    whole comparison is impossible if each point has at most one
    neighbour. Neither exclusion requires an order or a field. -/
theorem hs_retention_matching
    (one : ∀ x y t, Links K x t → Links K y t → x=y) :
    ¬ Concise.ContactInput.datum (Links K) ∧ ¬ WholeComparison K := by
  constructor
  · intro input
    obtain ⟨_,_,_,x,y,t,u,xt,yt,yu,xu⟩ := hs_fold_pattern.mp input
    exact xu ((one x y t xt yt).symm ▸ yu)
  intro whole
  obtain ⟨e,f,o,r⟩ := comparison_one.mp whole
  obtain ⟨t,et,ft⟩ := px_contact r
  have eq := one e f t et ft
  subst f
  exact (hs_echo_direction r).1 ⟨e,.inl rfl,fun _ => Iff.rfl⟩

#print axioms hs_retention_max
#print axioms hs_retention_expands
#print axioms hs_retention_matching
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
