import TempScale
import TempActual
import TempRigid


set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Temperature
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Plus Times)
open PencilMoves (product_axis zero_axis)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)

variable {X : Type} {Q : X → X → Prop} {K L : X → X → X → Prop}
variable {e f o x y z a b c d r s t u v m w : X}

open Growth Release

open NativeIncidencePlane (Power)
variable {i j : Nat} {h k l : X}

theorem carry (law : ReturnsAt K e f o) (ag : Agree K L) :
    Response K e f x i j w ↔ Response L e f x i j w := by
  have d := law.source.diagonal.tests
  have eq : Equivalent (Links K) (Links L) := fun a b => or_congr (ag.edges a b) (ag.edges b a)
  have mul := gap_times d eq
  have pow (n : Nat) (x z : X) : Power (Links K) e f x n z ↔ Power (Links L) e f x n z := by
    induction n generalizing z with
    | zero => exact and_congr (eq.radial e x) Iff.rfl
    | succ _ ih => exact exists_congr fun y => and_congr (ih y) (mul y x z)
  exact and_congr (exists_congr fun a => exists_congr fun b =>
    and_congr (gap_adjoint d eq a b) (mul _ _ _))
    (exists_congr fun u => exists_congr fun v => exists_congr fun s =>
      and_congr (ag x x u) (and_congr (pow i u v) (and_congr (pow j w s) (mul v s e))))

/-- Retaining a single numerical relative weight at a noncentral point
    across two different tables in exact agreement pins the temperature. -/
theorem fixed_reading (law : ReturnsAt K e f o) (reply : FullReply K L)
    (nx : ¬ Origin (Links K) x) {l m : Nat}
    (h : Response K e f x i j w) (g : Response L e f x l m w) : i*m=l*j :=
  rigidity law nx h ((carry law (MatchesAll.same (datum_full law.datum) reply)).mpr g)

/-- Exact old comparisons coexist with fixed finite temperature and new
    points. Every new witness has positive response at every represented
    reciprocal-even temperature and loses response in the cold limit. -/
theorem extension (law : ReturnsAt K e f o) {S : X → Prop}
    (fs : Batch S) (inh : ∃ x, S x) :
    Batch (Growth.Step K S) ∧
    (∀ L, FullReply K L →
      (∀ x y z, S x → S y → S z →
        (Growth.Seen L (Growth.Step K S) x y z ↔ Growth.Seen K S x y z)) ∧
      ∀ x i j w, Response K e f x i j w ↔ Response L e f x i j w) ∧
    ∃ x y, S x ∧ ¬ S y ∧ Growth.Seen K (Growth.Step K S) x x y ∧ Vanishes K e f y ∧
      ∀ n : Nat, ∃ w, Response K e f y (n+2) 1 w ∧ ¬ Origin (Links K) w := by
  have whole := datum_full law.datum
  obtain ⟨self,_,all⟩ := reflects whole
  obtain ⟨next,_,x,y,sx,ny,seen,_⟩ := self S fs inh
  obtain ⟨v,out,_,cold,live⟩ := forbidden law x
  have vy := datum_functional law.datum _ _ _ _ out seen.2.2.2
  subst v
  exact ⟨next,fun L l => ⟨(all L l S fs inh).2.1,fun _ _ _ _ =>
    carry law (MatchesAll.same whole l)⟩,x,y,sx,ny,seen,cold,live⟩

/-- An unmarked statement with just the original comparison condition. -/
theorem obstruction (whole : WholeComparison K) :
    ∃ e f o, ReturnsAt K e f o ∧
      (∀ i j, Decays K e f i j ↔ j < i) ∧
      (¬ Vanishes K e f o) ∧ K o o e ∧ Vanishes K e f e ∧
      ¬ ∃ S : X → Prop, (∃ x, S x) ∧ (∀ x, S x → ¬ Vanishes K e f x) ∧
        ∀ x y, S x → (∀ L, FullReply K L → L x x y) → S y := by
  obtain ⟨e,f,o,r⟩ := comparison_one.mp whole
  exact ⟨e,f,o,r,fun _ _ => sharp r,origin_retained r,r.1.1 o,
    emitted r (r.1.1 o),incompatible r⟩

#print axioms carry
#print axioms fixed_reading
#print axioms extension
#print axioms obstruction
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Temperature
