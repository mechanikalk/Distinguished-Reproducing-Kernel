import ReturnNextInfiniteEntry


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

variable {L : X → X → X → Prop} {S T U V : X → Prop}
variable {put : Nat → X} {C : Nat → X × X → X}

/-- It suffices to retest the relationships of incoming symmetric
    labels with a single anchor's diagonal. The two readouts may
    even choose their orders independently. -/
theorem nx_anchor (du : Partners K L e f o) (nh : ¬ Origin (Links K) h) :
    nx_return K L ↔
      ∀ x d t, ¬ SameRow (Links K) x h → K x h d → K h x d → K h h t →
        ∃ u v, (∃ a b, (K a b u ∧ K b a v) ∨ (L a b u ∧ L b a v)) ∧
          nx_echo K d t u v ∧ nx_echo L d t u v := by
  refine ⟨fun g x d t _ xh _ hh => g d t ⟨x,h,.inl xh⟩ ⟨h,h,.inl hh⟩,?_⟩
  intro test
  apply (nx_full du).mpr
  apply (sy_star_iff (datum_returns_at du.1) nh).mp
  rintro M N m ⟨x,d,t,fresh,xh,hx,hh,hit⟩
  obtain ⟨_,_,edge,pos,neg⟩ := test x d t fresh xh hx hh
  obtain ⟨i,j,u,v,ij,ji,same⟩ := nx_restore du edge pos neg
  exact ⟨i,j,u,v,ij,ji,m.probe_dilate.mpr ((same _ m.dilate).mp (m.probe_dilate.mp hit))⟩

/-- Recording both directions of return and their reconstruction
    rule requires no new rule for reading back the input. -/
theorem nx_fold (du : Partners K L e f o) (n : Nat) :
    let R := fold_record K n
    cl_datum K ↔ R (nx_return K L) ∧ R (nx_return L K) ∧
      R (nx_return K L ↔ cl_datum K) ∧
      R (nx_return K L ↔ ∀ S : X → Prop, Batch S → (∃ x, S x) → ∃ T, nx_stage K L S T) ∧
      R (∀ k : Nat, ∀ P : Prop, fold_record K k P ↔ P) := by
  intro R
  constructor
  · intro d
    have r := datum_returns_at du.1
    have put := fold_write r n
    have h := (nx_marked du).mpr d
    exact ⟨put _ h,put _ (nx_exchange.mp h),put _ (nx_marked du),
      put _ (nx_local du),(fold_rules r n).1⟩
  intro h
  exact (nx_marked du).mp (fold_read n _ h.1)

/-- Even the product and decay constraints do not force a history
    of weak dual steps covering the entire state. -/
theorem nx_gap :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o : X) (r : ReturnsAt K e f o),
      Partners K L e f o ∧ Expands K K ∧ (∃ D, ordered_products r.spine D) ∧
      (∀ i j, Temperature.Decays K e f i j ↔ j < i) ∧
      ¬ ∃ A : Nat → X → Prop, (∀ x, ∃ n, A n x) ∧
        ∀ n, nx_stage K L (A n) (A (n+1)) := by
  obtain ⟨X,K,e,f,o,r,_,ex,prod,dec,_,no,_⟩ := sy_gap
  have du := nx_partner r
  refine ⟨X,K,_,e,f,o,r,du,ex,prod,dec,?_⟩
  rintro ⟨A,cover,step⟩
  exact no ((sy_table_iff r).mpr ((nx_full du).mp (nx_from_history A cover step)))

#print axioms nx_anchor
#print axioms nx_fold
#print axioms nx_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
