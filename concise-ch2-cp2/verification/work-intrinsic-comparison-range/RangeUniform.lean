import RangeUnique


set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Plus Times)
open PencilMoves (product_axis zero_axis)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)

variable {X : Type} {Q : X → X → Prop} {K L : X → X → X → Prop}
variable {e f o x y z a b c d r s t u v m w : X}

open Growth Release Temperature

open NativeIncidencePlane (Power Numeral)
variable {i j : Nat} {h k l : X}

variable {S T : X → Prop} {q g i' j' : X} {n : Nat}

/-- An inclusion between all scalar tests at any single positive
    reciprocal exponent recovers exactly the five-entry order. -/
theorem tests (law : ReturnsAt K e f o) (hi : 1 ≤ i) :
    Precedes K x y ↔ ∀ m,
      (∃ w u, Weight K e f y i w ∧ Times (Links K) e f m w u ∧ NormBelow (Links K) e f e u) →
      (∃ w u, Weight K e f x i w ∧ Times (Links K) e f m w u ∧ NormBelow (Links K) e f e u) := by
  have p := (geometry law).1
  obtain ⟨d,_,ky,_⟩ := Release.rises law y
  obtain ⟨b,pow,_,_⟩ := powers p (norm_square_fixed p (diagonal law ky).1).1 i
  constructor
  · intro xy m test
    exact (power_scale law ky pow).mpr ((weight_iff law ky pow).mp test) x xy
  intro inc
  exact (power_cut law hi ky pow).mp (inc b ((power_cut law hi ky pow).mpr (reflexive law y)))

/-- Every history continuing all its diagonals cofinally dominates the
    raw stages at the same index. Its own earlier points need not persist. -/
theorem dominates (law : ReturnsAt K e f o) (A : Nat → X → Prop)
    (start : ∃ a, A 0 a) (step : ∀ j a b, A j a → K a a b → A (j+1) b) (n : Nat) :
    ∃ m, A n m ∧ ∀ x, Growth.Stage K n x → Precedes K x m := by
  induction n with
  | zero =>
    obtain ⟨m,init⟩ := start
    exact ⟨m,init,fun _ hx => (least law).mpr hx m⟩
  | succ n ih =>
    obtain ⟨m,sm,top⟩ := ih
    obtain ⟨d,_,row,_⟩ := Release.rises law m
    exact ⟨d,step n m d sm row,(transport law row (S:=Growth.Stage K n)).mpr top⟩

/-- A batch of generated points is eventually resolved at T=1/4 in
    every such history. A single stage works for all histories. -/
theorem uniform (law : ReturnsAt K e f o) (fs : Batch S) (get : ∀ x, S x → Generated K x) :
    ∃ n, ∀ j, n ≤ j → ∀ A : Nat → X → Prop, (∃ a, A 0 a) →
      (∀ k a b, A k a → K a a b → A (k+1) b) →
      ∃ m, A (j+2) m ∧ ∀ x, S x → ∃ w u, Weight K e f x 2 w ∧
        Times (Links K) e f m w u ∧ NormBelow (Links K) e f e u := by
  have p := (geometry law).1
  obtain ⟨n,y,sy,top⟩ := joint_stage law fs get
  refine ⟨n,?_⟩
  intro j le A start step
  obtain ⟨z,az,hi⟩ := dominates law A start step j
  have yz := hi y (Growth.later le sy)
  obtain ⟨a,b,ka,kb,_⟩ := Release.rises law z
  have sq := (diagonal law ka).1
  have ra := (norm_square_fixed p sq).1
  obtain ⟨_,aa⟩ := p.product ra ra
  have adb := step (j+1) a b (step j z a az ka) kb
  exact ⟨b,adb,fun x sx => (quarter law ka aa).mpr (grows_square law sq aa kb) x
    (chain law (top x sx) yz)⟩

/-- No radial-closure assumption on S. The criterion quantifies over
    every inhabited set that contains each of its own diagonal outputs. -/
theorem unique_diagonal (law : ReturnsAt K e f o) :
    Unique K ↔ ∀ S : X → Prop, (∃ y, S y) → (∀ y a, S y → K y y a → S a) →
      ∀ B : X → Prop, Batch B → ∃ m, S m ∧ ∀ x, B x → ∃ w u, Weight K e f x 2 w ∧
        Times (Links K) e f m w u ∧ NormBelow (Links K) e f e u := by
  constructor
  · intro eq S inh closed B fs
    obtain ⟨n,get⟩ := uniform law fs (fun x _ => (unique_iff law).mp eq x)
    exact get n (Nat.le_refl _) (fun _ => S) inh (fun _ => closed)
  intro all
  apply (unique_iff law).mpr
  intro x
  obtain ⟨inh,down,out⟩ := (fixed_iff law).mp (generated_fixed law)
  obtain ⟨m,sm,test⟩ := all (Generated K) inh (fun y a sy k => out y y a sy sy k)
    _ (Release.single x)
  obtain ⟨w,u,wt,mw,eu⟩ := test x rfl
  exact down x m sm (interior_below law ⟨2,1,w,u,Nat.le_refl 1,(sharp law).mpr (Nat.le_refl 2),
    (represented law).mpr wt,mw,eu⟩)

/-- All nonempty raw fixed states have the same full radial coverage
    precisely in the unique case. No additional condition on those states. -/
theorem unique_raw (law : ReturnsAt K e f o) :
    Unique K ↔ ∀ S : X → Prop, (∃ y, S y) → (∀ x, Growth.Step K S x ↔ S x) →
      ∀ x, Hull K S x := by
  constructor
  · intro eq S inh step x
    obtain ⟨n,m,sm,xm⟩ := (unique_iff law).mp eq x
    obtain ⟨a,sa,top⟩ := dominates law (fun _ => S) inh
      (fun _ y b sy k => (step b).mp (.inr ⟨y,y,sy,sy,k⟩)) n
    exact ⟨a,sa,chain law xm (top m sm)⟩
  intro all
  obtain ⟨inh,down,out⟩ := (fixed_iff law).mp (generated_fixed law)
  have step (x : X) : Growth.Step K (Generated K) x ↔ Generated K x :=
    ⟨fun h => h.elim id (fun ⟨a,b,ha,hb,k⟩ => out a b x ha hb k),Or.inl⟩
  apply (unique_iff law).mpr
  intro x
  obtain ⟨a,sa,xa⟩ := all _ inh step x
  exact down x a sa xa

#print axioms tests
#print axioms dominates
#print axioms uniform
#print axioms unique_diagonal
#print axioms unique_raw
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range
