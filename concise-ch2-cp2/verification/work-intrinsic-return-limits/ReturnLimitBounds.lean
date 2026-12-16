import ReturnLimitBase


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

/-- For a generated threshold, comparison with any single term is
    decidable. WLPO settles whether all those comparisons fail. -/
theorem lim_bounds_decide (h : rf_law Q e o) (s : Start Q e f o) (p : lim_wlpo)
    (S : Nat → X → Prop) (seq : lim_sequence S)
    (fixed : ∀ n z, S n z → Adjoint Q e f z z) (ca : cb_constructible Q e f o a) :
    lub_split_cut Q e f o (fun z => ∃ n, S n z) a ∨
      ¬ lub_split_cut Q e f o (fun z => ∃ n, S n z) a := by
  let P := fun n => ∃ z, S n z ∧ NormBelow Q e f a z
  have dec : ∀ n, P n ∨ ¬ P n := by
    intro n
    obtain ⟨z,sz,only⟩ := seq n
    rcases lub_decide_le h s (cb_real s ca) (fixed n z sz) with az|no
    · exact .inl ⟨z,sz,az⟩
    exact .inr (fun ⟨w,sw,aw⟩ => no (only w sw ▸ aw))
  rcases p P dec with none|some
  · exact .inr (fun cut => cut.2 (fun ⟨z,⟨n,sz⟩,az⟩ => none n ⟨z,sz,az⟩))
  exact .inl ⟨ca,fun no => some (fun n ⟨z,sz,az⟩ => no ⟨z,⟨n,sz⟩,az⟩)⟩

/-- With a zero term the generated cut is inhabited at zero. Density
    transfers the upper bounds of that cut back to the sequence. -/
theorem lim_bounds_zero (h : rf_law Q e o) (s : Start Q e f o)
    (c : lub_decided Q e f o) (p : lim_wlpo) (S : Nat → X → Prop) (seq : lim_sequence S)
    (fixed : ∀ n z, S n z → Adjoint Q e f z z) (start : S 0 o)
    (bound : ∃ b, lub_upper Q e f (fun z => ∃ n, S n z) b) :
    ∃ a, lub_upper Q e f (fun z => ∃ n, S n z) a ∧
      ∀ b, lub_upper Q e f (fun z => ∃ n, S n z) b → NormBelow Q e f a b := by
  let U := fun z => ∃ n, S n z
  have fix : ∀ z, U z → Adjoint Q e f z z := fun z ⟨n,sz⟩ => fixed n z sz
  have eq := lub_split_upper h s (lub_decided_dense h s c) fix
  have lo : lub_split_cut Q e f o U o :=
    ⟨cb_zero,fun no => no ⟨o,⟨0,start⟩,norm_refl s.1.spine (fixed 0 o start).1⟩⟩
  obtain ⟨b,ub⟩ := bound
  obtain ⟨z,up,least⟩ := c (lub_split_cut Q e f o U) (fun _ u => u.1)
    (fun _ ca => lim_bounds_decide h s p S seq fixed ca) ⟨o,lo⟩ ⟨b,(eq b).mp ub⟩
  exact ⟨z,(eq z).mpr up,fun w uw => least w ((eq w).mp uw)⟩

/-- Translate by the first term. The translated sequence starts at
    zero, even if the original sequence is entirely negative. -/
theorem lim_bounds (h : rf_law Q e o) (s : Start Q e f o)
    (c : lub_decided Q e f o) (p : lim_wlpo) (S : Nat → X → Prop) (seq : lim_sequence S)
    (fixed : ∀ n z, S n z → Adjoint Q e f z z)
    (bound : ∃ b, lub_upper Q e f (fun z => ∃ n, S n z) b) :
    ∃ a, lub_upper Q e f (fun z => ∃ n, S n z) a ∧
      ∀ b, lub_upper Q e f (fun z => ∃ n, S n z) b → NormBelow Q e f a b := by
  have g := s.1.spine
  have op := Seed.moves g.incidence g.moves
  obtain ⟨a,sa,_⟩ := seq 0
  have fa := fixed 0 a sa
  let V := fun n y => ∃ x, S n x ∧ Plus Q e f a y x
  have sv : lim_sequence V := by
    intro n
    obtain ⟨x,sx,only⟩ := seq n
    obtain ⟨y,ay⟩ := op.solve g.origin fa.1 (fixed n x sx).1
    refine ⟨y,⟨x,sx,ay⟩,?_⟩
    rintro w ⟨z,sz,aw⟩
    exact op.cancel g.origin (only z sz ▸ aw : Plus Q e f a w x) ay
  have fv : ∀ n y, V n y → Adjoint Q e f y y :=
    fun n _ ⟨x,sx,ay⟩ => norm_fixed_gap g fa (fixed n x sx) ay
  have start : V 0 o := ⟨a,sa,op.plus_zero fa.1 g.origin⟩
  have move {b : X} (ub : lub_upper Q e f (fun z => ∃ n, S n z) b) :
      ∃ d, Plus Q e f a d b ∧ lub_upper Q e f (fun z => ∃ n, V n z) d := by
    obtain ⟨d,ad⟩ := op.solve g.origin fa.1 ub.1.1
    refine ⟨d,ad,norm_fixed_gap g fa ub.1 ad,?_⟩
    rintro y ⟨n,x,sx,ay⟩
    exact (norm_add_iff g ay ad).mp (ub.2 x ⟨n,sx⟩)
  obtain ⟨b,ub⟩ := bound
  obtain ⟨d,_,ud⟩ := move ub
  obtain ⟨u,up,least⟩ := lim_bounds_zero h s c p V sv fv start ⟨d,ud⟩
  obtain ⟨w,au⟩ := op.sum_exists g.origin fa.1 up.1.1
  refine ⟨w,⟨fa.add g up.1 au au,?_⟩,?_⟩
  · rintro x ⟨n,sx⟩
    obtain ⟨y,ay⟩ := op.solve g.origin fa.1 (fixed n x sx).1
    exact (norm_add_iff g ay au).mpr (up.2 y ⟨n,x,sx,ay⟩)
  intro r ur
  obtain ⟨v,av,uv⟩ := move ur
  exact (norm_add_iff g au av).mpr (least v uv)

#print axioms lim_bounds_decide
#print axioms lim_bounds_zero
#print axioms lim_bounds
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
