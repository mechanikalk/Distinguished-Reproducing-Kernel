import ActionSelection

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l j' q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {k s : X}

namespace ActionFrame
open SymReturn
open ExtensionTest
open OrbitTest
open SymmetryTest
open RankTest
open MotionTest
open ReflectionTest
open Marks
open Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

variable {F : X → X → X}

/- A tree of evaluations on finite words. The last clause repeats
   the third letter for all indices above one, matching Probes.walk.
   Only the points in a single orbit are evaluated for each tree. -/
def Branches (K : X → X → X → Prop) :=
  ∀ x a b c, ∃ V : List Nat → X, V []=x ∧
    ∀ w, K (V w) a (V (0::w)) ∧ K (V w) b (V (1::w)) ∧
      ∀ k, K (V w) c (V (Nat.succ (Nat.succ k)::w))

theorem of_columns (all : ∀ y, Probes.Reads K y) : Branches K := by
  intro x a b c
  obtain ⟨A,u⟩ := all a
  obtain ⟨B,v⟩ := all b
  obtain ⟨C,w⟩ := all c
  let next (k : Nat) : X → X := match k with
    | 0 => A
    | 1 => B
    | _ => C
  exact ⟨fun s => s.foldr next x,rfl,fun _ => ⟨u _,v _,fun _ => w _⟩⟩

theorem of_function (F : X → X → X) : Branches (Entries F) :=
  of_columns (entries_read F)

/- The second tree supplies the reverse cells of the first. -/
theorem twin_step (r : ReturnsAt K e f o) (q : Twin (Links K) e f x y)
    (u : Flag (Links K) e f) (left : K x u.point a) (right : K y u.partner b) :
    Twin (Links K) e f a b := by
  have graph := exact_graph r (Q:=Links K) (fun _ _ => Iff.rfl)
  have rev := (paired_transpose r.source.diagonal.tests true u ⟨x,y,q⟩ b).mpr
    ((graph y u.partner b).mp right)
  exact cell_twin r left ((graph _ _ _).mpr rev)

theorem flag_branches (r : ReturnsAt K e f o) (s : Branches K) :
    Branches (Table K (Flag.point (Q:=Links K) (e:=e) (f:=f))) := by
  intro x a b c
  obtain ⟨V,v,run⟩ := s x.point a.point b.point c.point
  obtain ⟨W,w,back⟩ := s x.partner a.partner b.partner c.partner
  have twin (l : List Nat) : Twin (Links K) e f (V l) (W l) := by
    induction l with
    | nil => rw [v,w]; exact x.matchPoint
    | cons k l ih =>
      cases k with
      | zero => exact twin_step r ih a (run l).1 (back l).1
      | succ k =>
        cases k with
        | zero => exact twin_step r ih b (run l).2.1 (back l).2.1
        | succ i => exact twin_step r ih c ((run l).2.2 i) ((back l).2.2 i)
  refine ⟨fun l => ⟨V l,W l,twin l⟩,?_,run⟩
  have same (p q : Flag (Links K) e f) (a : p.point=q.point) (b : p.partner=q.partner) :
      p=q := by
    cases p; cases q; cases a; cases b; rfl
  exact same _ _ v w

#print axioms of_columns
#print axioms of_function
#print axioms twin_step
#print axioms flag_branches

end ActionFrame
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
