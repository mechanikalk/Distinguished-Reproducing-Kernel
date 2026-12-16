import ReturnHalfAvoid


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


variable {L : X → X → X → Prop}
variable {s n g : X}


variable {A B : X → X → X → X → Prop} {r q : X}

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}

/-- Schedule the unit first and then the compact quadrances of all
    listed points. Any common point is itself a realized quadrance
    that differs from every one of the scheduled readings. -/
theorem hr_missed (h : rf_law Q e o) (s : Start Q e f o) (g : Nat → X) :
    ∃ D, dy_chain Q e o D ∧ ∀ x, dy_common Q e D x →
      (∃ y, Projective.quadrance Q e true o y x) ∧
        ∀ n, ¬ Projective.quadrance Q e true o (g n) x := by
  have p := s.1.spine
  have test := norm_test p s.from_contact
  let S := fun n => Nat.casesOn (motive := fun _ => X → Prop) n
    (fun x => x=e) (fun i x => Projective.quadrance Q e true o (g i) x)
  have seq : lim_sequence S := by
    intro n
    cases n with
    | zero => exact ⟨e,rfl,fun _ hx => hx⟩
    | succ i =>
      obtain ⟨z,t,m,pin⟩ := metric_value p s.from_contact o (g i)
      exact ⟨z,⟨t,m⟩,fun w ⟨_,r⟩ => (pin w _ r).1⟩
  have fixed : ∀ n x, S n x → Adjoint Q e f x x := by
    intro n x sx
    cases n with
    | zero => exact (show x=e from sx).symm ▸ adjoint_unit p
    | succ i => exact ((lub_radial s).mp ⟨g i,sx⟩).1
  obtain ⟨W,path,skip⟩ := hr_avoid h s S seq fixed
  refine ⟨_,dy_path_chain s path,?_⟩
  intro x hit
  have miss (n : Nat) (sx : S n x) : False := by
    obtain ⟨j,a,b,w,no⟩ := skip n x sx
    exact no (hit a b ⟨j,w⟩)
  obtain ⟨lo,hi⟩ := hit o e ⟨0,path.1⟩
  have ox := (test o x).mp lo
  have xe := lub_lt s ((test x e).mp hi) (miss 0)
  exact ⟨(lub_radial s).mpr ⟨norm_square_fixed p (lub_cone s ox),ox,xe⟩,fun n => miss (n+1)⟩

/-- Existence of common points alone produces a point outside any
    specified listing, without assuming uniqueness. -/
theorem hr_escape (h : rf_law Q e o) (s : Start Q e f o)
    (hit : hr_hit Q e o) (g : Nat → X) : ∃ x, ∀ n, x ≠ g n := by
  obtain ⟨D,d,miss⟩ := hr_missed h s g
  obtain ⟨x,dx⟩ := hit D d
  obtain ⟨⟨y,q⟩,outside⟩ := miss x dx
  exact ⟨y,fun n eq => outside n (eq ▸ q)⟩

/-- A listing of every point gives an explicit chain with empty intersection. -/
theorem hr_empty (h : rf_law Q e o) (s : Start Q e f o) (listed : hr_listed X) :
    ∃ D, dy_chain Q e o D ∧ ∀ x, ¬ dy_common Q e D x := by
  obtain ⟨g,all⟩ := listed
  obtain ⟨D,d,miss⟩ := hr_missed h s g
  refine ⟨D,d,?_⟩
  intro x dx
  obtain ⟨⟨y,q⟩,outside⟩ := miss x dx
  obtain ⟨n,eq⟩ := all y
  exact outside n (eq.symm ▸ q)

#print axioms hr_missed
#print axioms hr_escape
#print axioms hr_empty
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
