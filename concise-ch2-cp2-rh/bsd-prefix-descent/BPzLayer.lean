import BPzLoss
import BPzFixed

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {E₀ : X → Prop}

/-- Compare both original depths on one row. The row may also be a
    fixed nonzero prime slice, in which case both results still concern F. -/
def BPzAt (Q : X → X → Prop) (e o : X) (F G : X → X → Prop) (i j : X) : Prop :=
  BPzFixed Q e o G ∧
  (BPzSmall Q e o G ↔ BPzBound Q e o G) ∧
  (BPzSmall Q e o G ↔ BOFades Q e o F j ∧ BPzLoss Q e o G) ∧
  (BPzSmall Q e o G → BOFades Q e o F i) ∧
  (BOFades Q e o F j → ¬ BOFades Q e o F i → ¬ BPzLoss Q e o G)

theorem bpz_at (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (here : BOFades Q e o F i ↔ BOThin Q e o G)
    (next : BOFades Q e o F j ↔ BOThin Q e o (BODiv Q e o G)) :
    BPzAt Q e o F G i j := by
  obtain ⟨sizes,iff',down⟩ := bpz_joint w data
  exact ⟨bpz_fixed w data,sizes,⟨fun small => ⟨next.mpr (iff'.mp small).1,(iff'.mp small).2⟩,
    fun h => iff'.mpr ⟨next.mp h.1,h.2⟩⟩,fun small => here.mpr (down small),
    fun fade miss loss => miss (here.mpr (down (iff'.mpr ⟨next.mp fade,loss⟩)))⟩

theorem bpz_slice (w : rw_marked Q e o f M D P) (ij : IntrinsicSum Q i e j)
    (active : BSlActive Q e o F G i d a)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) (dt : CountDvd Q e o d t) :
    BPzAt Q e o F (BSlSlice Q e o d t G) i j := by
  obtain ⟨data,_,test,_⟩ := active.2.2.2.2 t ht nt dt
  have base : BORepeat Q e o (BSlSlice Q e o d t G) o (BSlSlice Q e o d t G) :=
    bo_begin am_refl
  have step : IntrinsicSum Q o e e := an_swap w ((rc_add_zero w am_refl).mpr am_refl)
  exact bpz_at w data
    ((test o i (rc_null am_refl) ((rc_add_zero w am_refl).mpr am_refl)).symm.trans
      (bfs_thin w data base))
    ((test e j (count_one w) ij).symm.trans (bfs_thin w data (bo_more base step)))

/-- For each actual pick, retain the prime cell count and the first
    nonzero prime power it selects. Test both disjoint continuations at
    the same two depths and the same enlarged omission product. -/
def BPzMark (Q : X → X → Prop) (e o A B h i j : X) (H G : X → X → Prop) (p : X) : Prop :=
  BCnMark Q e o A B h i H G p ∧
  ∀ b y, BSlFork Q e o (BUCoeff Q e o A B h) G i p b y →
  ∀ d t a, rc_count Q e o d → ¬ SameRow Q d o → G d a → ¬ SameRow Q a o →
    rc_count Q e o t → ¬ SameRow Q t o → CountDvd Q e o d t → ¬ CountDvd Q e o p t →
    ∃ c u, am_mul Q e o b d c ∧ am_mul Q e o b t u ∧
      BSlSeparate Q e o G d t p c u ∧
      BPzAt Q e o (BUCoeff Q e o A B h) (BSlSlice Q e o d u G) i j ∧
      BPzAt Q e o (BUCoeff Q e o A B h) (BSlSlice Q e o c u G) i j

theorem bpz_mark (w : rw_marked Q e o f M D P) (ij : IntrinsicSum Q i e j)
    (mark : BCnMark Q e o A B h i H G p) : BPzMark Q e o A B h i j H G p := by
  refine ⟨mark,?_⟩
  intro b y fork d t a hd nd da na ht nt dt miss
  obtain ⟨c,u,_,bd,bt,_,hu,nu,du,cu,_,_,split,left,right⟩ :=
    fork.2.2 d t a hd nd da na ht nt dt miss
  exact ⟨c,u,bd,bt,split,bpz_slice w ij left hu nu du,bpz_slice w ij right hu nu cu⟩

#print axioms BPzAt
#print axioms bpz_at
#print axioms bpz_slice
#print axioms BPzMark
#print axioms bpz_mark
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
