import ReturnGrowReturn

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


open NativeIncidencePlane (Numeral)
variable {i' j' : Nat}

/-- A finite history of the observed displacement. The counter is
    external to the return condition. There is no choice of a sequence. -/
def gr_path (M : X → X → Prop) (x : X) (n : Nat) (y : X) :=
  ∀ P : Nat → X → Prop, P 0 x →
    (∀ i u v, P i u → M u v → P (i+1) v) → P n y

theorem gr_start (M : X → X → Prop) (x : X) : gr_path M x 0 x :=
  fun _ first _ => first

theorem gr_extend (r : gr_path M x i' y) (s : M y z) : gr_path M x (i'+1) z :=
  fun P first more => more _ _ _ (r P first more) s

theorem gr_total_path (h : gr_base Q e o M) (x : X) (n : Nat) : ∃ y, gr_path M x n y := by
  induction n with
  | zero => exact ⟨_,gr_start M x⟩
  | succ n ih =>
    obtain ⟨a,p⟩ := ih
    obtain ⟨b,ab⟩ := h.2.1.1.total a
    exact ⟨b,gr_extend p ab⟩

/-- Reading the displacement as addition suffices to transport the
    count to every starting position, including off-axis points. -/
theorem gr_add_step (p : Spine Q e f o) (sep : ∀ a b, SameRow Q a b → a=b)
    (xa : IntrinsicSum Q x a y) (ey : IntrinsicSum Q e y z) (ae : Plus Q e f a e b) :
    IntrinsicSum Q x b z := by
  have law := sum_laws p
  have ab := ((p.incidence.projective_plus p.moves _ _ _).mpr ae).2.2.2
  obtain ⟨w,yw⟩ := law.reversible.total y e
  obtain ⟨v,xv⟩ := law.reversible.total x b
  have eq : v=z := (sep _ _ (law.assoc xa ab yw xv)).symm.trans (sep _ _ (law.comm yw ey))
  exact eq ▸ xv

variable {Y : Type} {R : Y → Y → Prop} {G : X → Y → Prop} {E F O u' v' : Y}

theorem gr_count (h : ex_joint Q e o M) (d : Bridge Q R G) (de : G e E)
    (p : Spine R E F O) (sep : ∀ i j, SameRow R i j → i=j)
    (path : gr_path M x i' y) (dx : G x u') (dy : G y v') :
    ∃ a, Numeral R E F i' a ∧ IntrinsicSum R u' a v' := by
  refine path (fun n y => ∀ v, G y v → ∃ a, Numeral R E F n a ∧ IntrinsicSum R u' a v) ?_ ?_ v' dy
  · intro b xb
    have eq := sep _ _ ((ir_push_row d dx xb).mp (fun _ => Iff.rfl))
    subst b
    exact ⟨O,p.origin, ((sum_laws p).reversible.zero p.origin u').2⟩
  intro i z w ih zw v wv
  obtain ⟨u,zu⟩ := d.left z
  obtain ⟨a,ha,ua⟩ := ih u zu
  obtain ⟨a',_,mk,only⟩ := index_value p i
  obtain rfl := only a ha
  obtain ⟨b,ab⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin (b:=E) mk.radial (.inl rfl)
  have ey := (ir_carry_sum d de zu wv).mp ((ex_add h _ _).mpr ⟨_,zw,fun _ => Iff.rfl⟩)
  exact ⟨b,⟨_,ha,ab⟩,gr_add_step p sep ua ey ab⟩

#print axioms gr_path
#print axioms gr_start
#print axioms gr_extend
#print axioms gr_total_path
#print axioms gr_add_step
#print axioms gr_count
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
