import NativeFrameSymmetry
import NativeFrameTranslate
import NativeFrameAxis
import NativeFrameCubic

/-! Keep the output of each comparison literally fixed. The only row
relation used for the action, the centre and the period is obtained from
the input table. No pole, second direction or orientation is marked. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l m : X}

variable {K : X → X → X → Prop} {S : X → X → Prop}

/-- Compare entire tables even when a point has several representatives. -/
def KeepsLabels (K : X → X → X → Prop) (S : X → X → Prop) :=
  ∀ {x y u v}, S x u → S y v → ∀ z, K x y z ↔ K u v z

structure TableAction (K : X → X → X → Prop) (S : X → X → Prop) : Prop where
  total : ∀ x, ∃ y, S x y
  onto : ∀ y, ∃ x, S x y
  respects : ∀ {x y u v}, SameRow (KernelEdges K) x u → SameRow (KernelEdges K) y v →
    S x y → S u v
  compares : KeepsLabels K S

def TableSelected (K : X → X → X → Prop) (S : X → X → Prop) :=
  TableAction K S ∧
  (∀ T, TableAction K T → ∀ {x y u v}, T x u → T y v → (S x y ↔ S u v)) ∧
  PeriodFour (KernelEdges K) S

theorem KeepsLabels.edges (c : KeepsLabels K S) (sx : S x u) (sy : S y v) :
    KernelEdges K x y ↔ KernelEdges K u v :=
  exists_congr fun z => exists_congr fun _ => and_congr (c sx sy z) Iff.rfl

/-- Decode just incidence here. Using the full readback transport
would unnecessarily bring in the recursion for transporting powers. -/
theorem RealizesKernel.direct_edges (h : RealizesKernel Q e f i K) (x y : X) :
    Q x y ↔ KernelEdges K x y :=
  (kernel_edges h.1 x y).trans (exists_congr fun z => exists_congr fun w =>
    and_congr (h.2 x y z).symm ((constant_row h.1 (x:=z) (z:=w)).trans
      (h.constant z w).symm))

theorem RealizesKernel.correspondence (h : RealizesKernel Q e f i K)
    (total : ∀ x, ∃ y, S x y) (onto : ∀ y, ∃ x, S x y) (c : KeepsLabels K S) :
    Bridge Q Q S :=
  ⟨total,onto,fun sx sy => (h.direct_edges _ _).trans
    ((c.edges sx sy).trans (h.direct_edges _ _).symm)⟩

theorem RealizesKernel.rows (h : RealizesKernel Q e f i K) (x y : X) :
    SameRow (KernelEdges K) x y ↔ SameRow Q x y :=
  ⟨fun s z => (h.direct_edges _ _).trans ((s z).trans (h.direct_edges _ _).symm),
   fun s z => (h.direct_edges _ _).symm.trans ((s z).trans (h.direct_edges _ _))⟩

theorem RealizesKernel.period (h : RealizesKernel Q e f i K) (S : X → X → Prop) :
    PeriodFour (KernelEdges K) S ↔ PeriodFour Q S := by
  constructor
  · rintro ⟨four,x,y,z,p,q,ne⟩
    exact ⟨fun _ _ _ _ _ a b c d => (h.rows _ _).mp (four _ _ _ _ _ a b c d),
      x,y,z,p,q,fun eq => ne ((h.rows _ _).mpr eq)⟩
  · rintro ⟨four,x,y,z,p,q,ne⟩
    exact ⟨fun _ _ _ _ _ a b c d => (h.rows _ _).mpr (four _ _ _ _ _ a b c d),
      x,y,z,p,q,fun eq => ne ((h.rows _ _).mp eq)⟩

theorem RealizesKernel.of_pair (h : RealizesKernel Q e f i K)
    (c : KeepsLabels (Pairing Q e f) S) : KeepsLabels K S := by
  intro x y u v sx sy z
  refine (h.2 _ _ _).trans (Iff.trans ?_ (h.2 _ _ _).symm)
  exact exists_congr fun a => exists_congr fun _ => and_congr (c sx sy a) Iff.rfl

theorem RealizesKernel.action (h : RealizesKernel Q e f i K)
    (d : PairAction Q e f S) : TableAction K S :=
  ⟨d.total,d.onto,fun a b => d.respects ((h.rows _ _).mp a) ((h.rows _ _).mp b),
    h.of_pair d.pairing⟩

/-- Stabilizer of the first unit. The second unit may move. -/
theorem cubic_stabilizer (h : Three Q e f i) {p : Relabel Q Q} (pe : p.send e=e) :
    KernelFixed (Compact Q e f) p.send ↔ p.send i=i := by
  constructor
  · intro fixed
    rcases (moved_roots h pe).2 with eq|opp
    · exact eq
    · exact False.elim (cubic_excludes h opp p.send pe rfl fixed)
  · intro pi x y z
    obtain ⟨a,ra,c,uniq⟩ := compact_value h x y
    have t := (p.kernel e f true x y a).mp c
    rw [pe,axis_fixed h pe pi ra] at t
    have r := ((moved_frame h pe).kernel true _ _ _).mpr t
    exact ⟨fun d => uniq _ d ▸ r,fun d => compact_unique h r d ▸ c⟩

#print axioms RealizesKernel.direct_edges
#print axioms RealizesKernel.correspondence
#print axioms RealizesKernel.period
#print axioms RealizesKernel.action
#print axioms cubic_stabilizer
end Concise.NativeIncidenceDiagram.LocalBook.Profile
