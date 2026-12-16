import ReturnNormScale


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

/-- A response at a specified midpoint is equivalent to the existence
    of a phase and a represented magnitude for the half-difference.
    Both factors are then uniquely determined by the ordered pair. -/
theorem nr_thermal (r : ReturnsAt K e f o) (hit : K x y o) (inv : Times (Links K) e f x y e)
    (mx : Plus (Links K) e f m d x) (ym : Plus (Links K) e f y d m) :
    let Q := Links K
    (∃ w, Temperature.Response K e f m 3 2 w) ↔
      ∃ i b, AxialPhase Q e f o i ∧ SquareValue Q e f b ∧ Times Q e f i b d ∧
        ∀ j a, AxialPhase Q e f o j → SquareValue Q e f a → Times Q e f j a d →
          j=i ∧ a=b := by
  intro Q
  obtain ⟨p,_,ab,_⟩ := geometry r
  obtain ⟨_,_,_,_,mb,_,dc,sd,ma,dt,gap,nt⟩ := nr_reciprocal r hit inv mx ym
  apply (ordered_heat_point r (line_pair p mb.radial mb ma) gap).trans
  constructor
  · rintro ⟨b,sb,bb⟩
    obtain ⟨i,ph,ib⟩ := nr_quotient p ab dc sd dt nt sb bb
    exact ⟨i,b,ph,sb,ib,fun _ _ => nr_unique p ab dc dt nt ph sb ib⟩
  rintro ⟨i,b,ph,sb,ib,_⟩
  exact ⟨b,sb,nr_square p ab dc dt sb ib ph⟩

theorem nr_phase_code (r : ReturnsAt K e f o) (ph : AxialPhase (Links K) e f o i) :
    ∃ A, ordered_phase r.spine A ∧ A.val i := by
  obtain ⟨j,ij,unit,s⟩ := ph
  have ai : (polar_code_of i ij.radial).val i := rfl
  exact ⟨_,(ordered_phase_read r ai ((polar_code_neg_read r.spine ai).mpr s)).mpr
    ((Cycle.output_iff r).mpr ⟨ij,unit,s⟩),ai⟩

/-- A fixed, ordered pair determines the orientation of every
    successful normalized product law with that observed scale. -/
theorem nr_products (r : ReturnsAt K e f o)
    (hit : K x y o) (inv : Times (Links K) e f x y e)
    (mx : Plus (Links K) e f m d x) (ym : Plus (Links K) e f y d m)
    (heat : ∃ w, Temperature.Response K e f m 3 2 w) :
    let p := r.spine
    ∃ A i b, ordered_phase p A ∧ A.val i ∧ SquareValue (Links K) e f b ∧
      Times (Links K) e f i b d ∧ ordered_products p (ordered_scale p A) ∧
      ∀ B j a, ordered_phase p B → B.val j → SquareValue (Links K) e f a →
        Times (Links K) e f j a d → polar_code_eq B A ∧ a=b := by
  intro p
  obtain ⟨i,b,ph,sb,ib,only⟩ := (nr_thermal r hit inv mx ym).mp heat
  obtain ⟨A,pa,ai⟩ := nr_phase_code r ph
  refine ⟨A,i,b,pa,ai,sb,ib,ordered_words r pa (fun _ => (ordered_pair (Links K) e).refl _),?_⟩
  intro B j a pb bj sa ja
  obtain ⟨eq,ab⟩ := only j a (ordered_split_axis p bj pb) sa ja
  exact ⟨(polar_code_iff bj ai).mpr eq,ab⟩

#print axioms nr_thermal
#print axioms nr_phase_code
#print axioms nr_products
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
