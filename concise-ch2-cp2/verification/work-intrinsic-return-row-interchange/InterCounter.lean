import InterLive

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

variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
variable {L : X → X → X → Prop}

variable {p q r s n g : X}

/-- Remove just the requirement that the transverse row be nonblank. -/
def il_thin (Q : X → X → Prop) (e o f : X) (M P : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ pmx_map Q M ∧ M o e ∧
    sx_quiet Q e f ∧ rw_step Q e f M ∧ dc_grid Q e o P

/-- Three isolated loops and one blank row. -/
inductive ILPoint where
  | blank | first | second | third

def il_loops : ILPoint → ILPoint → Prop :=
  ILPoint.rec (motive := fun _ => ILPoint → Prop)
    (fun _ => False)
    (ILPoint.rec (motive := fun _ => Prop) False True False False)
    (ILPoint.rec (motive := fun _ => Prop) False False True False)
    (ILPoint.rec (motive := fun _ => Prop) False False False True)

def il_cycle : ILPoint → ILPoint
  | .blank => .blank
  | .first => .second
  | .second => .third
  | .third => .first

def il_swap : ILPoint → ILPoint
  | .blank => .first
  | .first => .blank
  | .second => .second
  | .third => .third

def il_graph (r : ILPoint → ILPoint) (x y : ILPoint) := r x = y

theorem il_loop_eq {x y : ILPoint} (xy : il_loops x y) : x = y := by
  cases x <;> cases y <;> first | rfl | exact False.elim xy

theorem il_label {x y : ILPoint} (r : SameRow il_loops x y) : x = y := by
  have split (u : ILPoint) : u = .blank ∨ il_loops u u := by
    cases u <;> first | exact .inl rfl | exact .inr True.intro
  rcases split x with bx | xx
  · rcases split y with by' | yy
    · exact bx.trans by'.symm
    exact il_loop_eq ((r y).mpr yy)
  exact (il_loop_eq ((r x).mp xx)).symm

/-- Every pair lies on a common axis. Distinct labels have no shared contact. -/
theorem il_radial (x y : ILPoint) : Radial il_loops x y := by
  have split : x = y ∨ ¬ il_loops x y := by
    cases x <;> cases y <;> first | exact .inl rfl | exact .inr (fun h => h)
  rcases split with eq|miss
  · exact .inl eq
  right
  rintro ⟨t,xt,yt⟩
  exact miss ((il_loop_eq yt).symm ▸ xt)

theorem il_shift4 : pmx_map il_loops (il_graph il_swap) := by
  refine ⟨fun x => ⟨_,rfl⟩,fun y => ⟨il_swap y,?_⟩,?_⟩
  · cases y <;> rfl
  rintro k x y _ _ _ rfl rfl s
  obtain rfl := il_label (x := x) (y := y) (fun t => s t (il_radial k t))
  exact fun _ _ => Iff.rfl

theorem il_split4 : rw_step il_loops .first .blank (il_graph il_swap) := by
  rintro x _ rfl
  cases x
  · exact .inl ⟨.first,il_radial _ _,True.intro⟩
  · exact .inr ⟨True.intro,.inl (rw_align (il_radial _ _))⟩
  · exact .inl ⟨.second,il_radial _ _,True.intro⟩
  · exact .inl ⟨.third,il_radial _ _,True.intro⟩

theorem il_pair4 : pmv_pair il_loops (il_graph il_cycle) (il_graph il_cycle) := by
  have motion : LineMotion il_loops (il_graph il_cycle) := by
    refine ⟨fun x => ⟨_,rfl⟩,fun y => ⟨il_cycle (il_cycle y),?_⟩,
      fun _ _ => ⟨fun _ => rw_align (il_radial _ _),fun _ => rw_align (il_radial _ _)⟩⟩
    cases y <;> rfl
  refine ⟨motion,motion,?_⟩
  rintro x y _ _ rfl rfl xy
  obtain rfl := il_loop_eq xy
  cases x <;> exact xy

/-- The two-step paths use the identity, the inverse cycle and the
    forward cycle respectively. Both paths in each test end at second. -/
theorem il_grid4 : dc_grid il_loops .first .blank (il_graph il_cycle) := by
  refine ⟨⟨_,.second,.third,il_pair4,rfl,rfl,fun row => (row .second).mp True.intro⟩,?_⟩
  intro a _
  cases a
  · exact .inl am_refl
  · exact .inr ⟨_,_,.first,pmv_of (sc_refl il_loops),rfl,rfl,
      .first,.second,.first,.second,⟨.first,rfl,rfl⟩,rfl,
      ⟨.second,rfl,rfl⟩,⟨.first,rfl,rfl⟩,rfl⟩
  · have inv := pmv_join il_pair4 il_pair4
    exact .inr ⟨_,_,.third,inv,⟨.second,rfl,rfl⟩,⟨.first,rfl,rfl⟩,
      .third,.first,.first,.second,
      ⟨.second,⟨.first,rfl,rfl⟩,⟨.third,rfl,rfl⟩⟩,rfl,
      ⟨.third,⟨.second,rfl,rfl⟩,⟨.first,rfl,rfl⟩⟩,
      ⟨.third,⟨.second,rfl,rfl⟩,⟨.first,rfl,rfl⟩⟩,rfl⟩
  · exact .inr ⟨_,_,.second,il_pair4,rfl,rfl,
      .second,.third,.first,.second,⟨.third,rfl,rfl⟩,rfl,
      ⟨.first,rfl,rfl⟩,⟨.second,rfl,rfl⟩,rfl⟩

/-- A blank transverse point permits collapse to a single direction.
    No choice of marks on the same table repairs the lost condition. -/
theorem il_counter : ∃ (X : Type) (Q : X → X → Prop) (e o f : X) (M P : X → X → Prop),
    il_thin Q e o f M P ∧ ¬ ∃ a, il_at Q a := by
  refine ⟨ILPoint,il_loops,.first,.blank,.blank,il_graph il_swap,il_graph il_cycle,
    ⟨?_,il_shift4,rfl,fun _ _ h => h,il_split4,il_grid4⟩,?_⟩
  · intro x y h
    obtain rfl := il_loop_eq h
    exact h
  rintro ⟨_,_,_,_,_,w⟩
  exact il_outside w (fun y => rw_align (il_radial _ y))

#print axioms il_thin
#print axioms ILPoint
#print axioms il_loops
#print axioms il_cycle
#print axioms il_swap
#print axioms il_graph
#print axioms il_loop_eq
#print axioms il_label
#print axioms il_radial
#print axioms il_shift4
#print axioms il_split4
#print axioms il_pair4
#print axioms il_grid4
#print axioms il_counter
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
