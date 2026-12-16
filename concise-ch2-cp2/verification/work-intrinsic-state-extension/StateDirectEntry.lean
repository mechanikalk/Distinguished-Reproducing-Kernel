import StateDirectRoute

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


variable {S T : X → Prop}


/-- Each finite round strictly enlarges a nonempty finite input,
    and each comparison already present survives every full reply. -/
theorem se_round_strict (r : ReturnsAt K e f o) (fs : Batch S)
    (live : ∃ x, S x) (step : se_round K S T) :
    (∀ x, S x → T x) ∧ (∃ y, T y ∧ se_anchor K S y) ∧
      ∀ L, FullReply K L → ∀ x y z, S x → S y → S z →
        (Growth.Seen L T x y z ↔ Growth.Seen K S x y z) := by
  have sub (x : X) (sx : S x) := step.2.1 x (.inl sx)
  obtain ⟨v,h⟩ := se_fresh r fs live
  obtain ⟨m,sm,mm⟩ := h.1
  refine ⟨sub,⟨v,step.2.1 v (.inr ⟨m,m,sm,sm,mm⟩),h⟩,?_⟩
  intro L reply x y z sx sy sz
  have eq := MatchesAll.same (datum_full r.datum) reply x y z
  exact ⟨fun a => ⟨sx,sy,sz,eq.mpr a.2.2.2⟩,
    fun a => ⟨sub x sx,sub y sy,sub z sz,eq.mp a.2.2.2⟩⟩

/-- The three finite rounds are sharp already for one target.
    The lower bound allows all witnesses in the first two rounds. -/
theorem se_three (r : ReturnsAt K e f o) :
    (∀ S T : X → Prop, Batch S → (∃ x, S x) → Batch T →
      ∃ A B C, se_round K S A ∧ se_round K A B ∧ se_round K B C ∧ ∀ t, T t → C t) ∧
    ∃ t, ∀ A B, se_round K (fun x => x=o) A → se_round K A B → ¬ B t := by
  constructor
  · intro S T fs live ft
    obtain ⟨A,B,C,a,b,c,sub,_⟩ := se_route r fs live ft
    exact ⟨A,B,C,a,b,c,sub⟩
  obtain ⟨t,miss,_⟩ := st_sharp r
  refine ⟨t,?_⟩
  intro A B a b bt
  apply miss
  have sub := a.2.2
  rcases b.2.2 t bt with (s|⟨i,j,hi,hj,k⟩)|⟨i,j,hi,hj,k⟩
  · exact st_old (sub _ s)
  · exact .inl (.inr ⟨i,j,sub i hi,sub j hj,k⟩)
  exact .inr ⟨i,j,sub i hi,sub j hj,k⟩

/-- The whole finite extension, including all assigned rows and
    outputs, can be included using three finite copying rounds.
    The final round can contain other authorized points. -/
theorem se_realize (r : ReturnsAt K e f o) (fs : Batch S) (live : ∃ x, S x) :
    ∃ T A B C, se_larger K S T ∧ se_round K S A ∧ se_round K A B ∧
      se_round K B C ∧ ∀ t, T t → C t := by
  obtain ⟨T,step⟩ := se_extend r fs live
  obtain ⟨A,B,C,h⟩ := (se_three r).1 S T fs live step.1
  exact ⟨T,A,B,C,step,h⟩

/-- With one common fresh anchor per stage, direct copies persist
    for all finite horizons even on the real example. This does
    not force the stronger comparison of the two new outputs. -/
theorem se_direct_gap :
    ∃ (X : Type) (K : X → X → X → Prop), WholeComparison K ∧
      (∀ (S : X → Prop) (n : Nat), Batch S → (∃ x, S x) →
        ∃ A : Nat → X → Prop, A 0 = S ∧ ∀ k, k<n → se_larger K (A k) (A (k+1))) ∧
      (∀ h, ¬ Origin (Links K) h → ¬ cl_identity K h) ∧ ¬ cl_datum K := by
  obtain ⟨X,K,e,f,o,r,_,_,_,_,no,gap⟩ := cl_real
  exact ⟨X,K,datum_full r.datum,fun _ n => se_history r n,no,
    fun d => gap (cl_exact.mp d).2⟩

/-- The very same new endpoints work simultaneously at every
    later stage and under every full reply. Each ordered label is
    present there together with the two inputs. -/
theorem se_readback (r : ReturnsAt K e f o) {A : Nat → X → Prop} {n : Nat}
    (steps : ∀ k, k<n → se_larger K (A k) (A (k+1))) {i : Nat} (lt : i<n) :
    ∃ y, se_anchor K (A i) y ∧ ∀ a b, cl_emits K (A i) a → cl_emits K (A i) b →
      ∃ x, (∀ w, Growth.Step K (A i) w → ¬ SameRow (Links K) x w) ∧
        SameProbes (Links K) a b x y ∧
        ∀ j, i<j → j≤n → ∀ L, FullReply K L → ∀ z,
          (K a b z ↔ Growth.Seen L (A j) x y z) ∧
          (K b a z ↔ Growth.Seen L (A j) y x z) := by
  obtain ⟨_,_,y,anc,_,get,_,_,read,_⟩ := steps i lt
  refine ⟨y,anc,?_⟩
  intro a b ha hb
  obtain ⟨x,xx⟩ := get a b ha hb
  obtain ⟨_,_,_,fresh,same,copy,s,t,xy,yx⟩ := read _ _ xx
  refine ⟨x,fresh,same,?_⟩
  intro j ij jn L reply z
  have sub {v : X} : A (i+1) v → A j v := se_includes steps ij jn
  have push {u v d : X} (cell : Growth.Seen K (A (i+1)) u v d) :
      K u v z ↔ Growth.Seen L (A j) u v z := by
    have eq := MatchesAll.same (datum_full r.datum) reply u v z
    refine ⟨fun uv => ⟨sub cell.1,sub cell.2.1,?_,eq.mp uv⟩,fun g => eq.mpr g.2.2.2⟩
    exact (datum_functional r.datum _ _ _ _ cell.2.2.2 uv) ▸ sub cell.2.2.1
  exact ⟨(copy z).1.trans (push xy),(copy z).2.trans (push yx)⟩

#print axioms se_round_strict
#print axioms se_three
#print axioms se_realize
#print axioms se_direct_gap
#print axioms se_readback
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
