import RangeFixed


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

/-- Passing to all dominated points changes none of the upper-bound
    tests, even for an arbitrary initial predicate. -/
theorem hull_test (law : ReturnsAt K e f o) :
    (∀ x, Hull K S x → Precedes K x m) ↔ (∀ x, S x → Precedes K x m) := by
  constructor
  · exact fun all x sx => all x ⟨x,sx,reflexive law x⟩
  rintro all x ⟨y,sy,xy⟩
  exact chain law xy (all y sy)

theorem maximal (law : ReturnsAt K e f o) (n : Nat) :
    ∃ m, Growth.Stage K n m ∧ ∀ x, Growth.Stage K n x → Precedes K x m := by
  obtain ⟨p,anc,_⟩ := geometry law
  obtain ⟨m,sm,top⟩ := History.stage_max law n
  refine ⟨m,sm,?_⟩
  intro x sx
  have mx := nonnegative p anc (top x sx).1
  have mm := nonnegative p anc (top m sm).1
  exact (cone_iff law mx mm).mpr (top x sx).2

theorem principal (law : ReturnsAt K e f o) (sm : S m) (top : ∀ x, S x → Precedes K x m) :
    ∀ x, Hull K S x ↔ Precedes K x m :=
  fun x => ⟨(hull_test law).mpr top x,fun le => ⟨m,sm,le⟩⟩

/-- Exact commutation along the generated stages. Each mixed comparison
    of already dominated points stays inside the same next radius. -/
theorem stage_update (law : ReturnsAt K e f o) (n : Nat) (x : X) :
    Hull K (Growth.Step K (Hull K (Growth.Stage K n))) x ↔
      Hull K (Growth.Stage K (n+1)) x := by
  obtain ⟨m,sm,top⟩ := maximal law n
  obtain ⟨d,_,row,_⟩ := Release.rises law m
  have sd : Growth.Stage K (n+1) d := .inr ⟨m,m,sm,sm,row⟩
  have hm : Hull K (Growth.Stage K n) m := ⟨m,sm,reflexive law m⟩
  have hd : Growth.Step K (Hull K (Growth.Stage K n)) d := .inr ⟨m,m,hm,hm,row⟩
  exact (principal law hd ((transport law row).mpr ((hull_test law).mpr top)) x).trans
    (principal law sd ((transport law row (S:=Growth.Stage K n)).mpr top) x).symm

theorem stage_increases (law : ReturnsAt K e f o) (n : Nat) :
    (∀ x, Hull K (Growth.Stage K n) x → Hull K (Growth.Stage K (n+1)) x) ∧
    ∃ d, Hull K (Growth.Stage K (n+1)) d ∧ ¬ Hull K (Growth.Stage K n) d := by
  obtain ⟨m,sm,top⟩ := maximal law n
  obtain ⟨d,_,row,_⟩ := Release.rises law m
  refine ⟨?_,d,⟨d,.inr ⟨m,m,sm,sm,row⟩,reflexive law d⟩,
    fun h => (inflation law row).2 ((principal law sm top d).mp h)⟩
  rintro x ⟨z,sz,xz⟩
  exact ⟨z,.inl sz,xz⟩

/-- The union of the observed radii. -/
def Generated (K : X → X → X → Prop) (x : X) : Prop :=
  ∃ n, Hull K (Growth.Stage K n) x

theorem generated_fixed (law : ReturnsAt K e f o) : Fixed K (Generated K) := by
  have later {a b : Nat} (le : a ≤ b) {x : X} :
      Hull K (Growth.Stage K a) x → Hull K (Growth.Stage K b) x := by
    rintro ⟨m,sm,xm⟩
    exact ⟨m,Growth.later le sm,xm⟩
  apply (fixed_iff law).mpr
  refine ⟨⟨o,0,o,(geometry law).1.origin,reflexive law o⟩,?_,?_⟩
  · rintro x y ⟨n,m,sm,ym⟩ xy
    exact ⟨n,m,sm,chain law xy ym⟩
  rintro x y z ⟨i,xi⟩ ⟨j,yj⟩ k
  have hx := later (Nat.le_add_right i j) xi
  have hy := later (Nat.le_add_left j i) yj
  exact ⟨i+j+1,(stage_update law (i+j) z).mp ⟨z,.inr ⟨x,y,hx,hy,k⟩,reflexive law z⟩⟩

theorem generated_iff (law : ReturnsAt K e f o) :
    Generated K x ↔ ∀ S : X → Prop, Fixed K S → S x := by
  constructor
  · rintro ⟨n,h⟩ S fix
    exact contains law fix n x h
  exact fun all => all (Generated K) (generated_fixed law)

#print axioms hull_test
#print axioms maximal
#print axioms principal
#print axioms stage_update
#print axioms stage_increases
#print axioms Generated
#print axioms generated_fixed
#print axioms generated_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range
