import ReturnCompletionSchedule
import ReturnCompletionPreserve
import ReturnCompletionDensity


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

/-- The finite traces of the nested intervals give more than omission
    of each batch. For each scheduled value they determine on which
    side of the cut that value lies, even without a supremum. -/
theorem lub_dec_separate (h : rf_law Q e o) (s : Start Q e f o)
    (S : Nat → X → Prop) (fin : ∀ n, Batch (S n))
    (fixed : ∀ n z, S n z → Adjoint Q e f z z)
    (ax : Adjoint Q e f x x) (ay : Adjoint Q e f y y) (xy : NormLess Q e x y) :
    ∃ U, U x ∧ lub_upper Q e f U y ∧ (∀ a, U a → Adjoint Q e f a a) ∧
      ∀ n z, S n z → (∃ a, U a ∧ NormLess Q e z a) ∨
        ∃ b, lub_upper Q e f U b ∧ NormLess Q e b z := by
  obtain ⟨U,xu,up,fix,avoid⟩ := lub_nest_cut s S (fun n => lub_avoid Q e f o (S n))
    (fun n _ _ fx fy lt => lub_avoid_step h s (fin n) (fixed n) fx fy lt) ax ay xy
  refine ⟨U,xu,up,fun a t => (fix a t).1,?_⟩
  intro n z hit
  obtain ⟨u,v,uu,ub,no⟩ := avoid n
  have fz := fixed n z hit
  rcases lub_cases h s fz (fix u uu).1 with zu|uz
  · exact .inl ⟨u,uu,zu⟩
  exact .inr ⟨v,ub,(lub_cases h s ub.1 fz).resolve_right (no z hit uz)⟩

/-- An exhaustive schedule yields a bounded predicate of generated,
    realized compact readings. Membership is decidable on the generated
    line, but this predicate has no least upper bound on the fixed line. -/
theorem lub_dec_gap (h : rf_law Q e o) (s : Start Q e f o) (p : lub_dense Q e f o)
    (B : Nat → X → Prop) (fin : ∀ n, Batch (B n))
    (fixed : ∀ n z, B n z → Adjoint Q e f z z)
    (all : ∀ x z, Projective.quadrance Q e true o x z → ∃ n, B n z) :
    ∃ W, W o ∧ (∀ z, W z → cb_constructible Q e f o z ∧
        ∃ x, Projective.quadrance Q e true o x z) ∧
      (∀ z, cb_constructible Q e f o z → W z ∨ ¬ W z) ∧
      (∃ b, lub_upper Q e f W b) ∧
      ¬ ∃ z, lub_upper Q e f W z ∧ ∀ b, lub_upper Q e f W b → NormBelow Q e f z b := by
  have g := s.1.spine
  have fo := adjoint_zero g
  obtain ⟨a,fa,oa,ae⟩ := lub_nest_half s
  obtain ⟨U,uo,up,fix,sep⟩ := lub_dec_separate h s B
    fin fixed fo fa oa
  have side {z : X} (fz : Adjoint Q e f z z) (oz : NormBelow Q e f o z)
      (za : NormBelow Q e f z a) :
      (∃ t, U t ∧ NormLess Q e z t) ∨ ∃ b, lub_upper Q e f U b ∧ NormLess Q e b z := by
    obtain ⟨x,read⟩ := (lub_radial s).mpr
      ⟨fz,oz,norm_strict_right g s.from_contact za ae⟩
    obtain ⟨n,sz⟩ := all x z read
    exact sep n z sz
  let W := fun z => cb_constructible Q e f o z ∧ NormBelow Q e f o z ∧
    ∃ t, U t ∧ NormLess Q e z t
  have transfer {b : X} (ub : lub_upper Q e f U b) : lub_upper Q e f W b := by
    refine ⟨ub.1,?_⟩
    rintro z ⟨_,_,t,ut,zt⟩
    exact norm_trans g s.from_contact (lub_le s zt) (ub.2 t ut)
  have wa := transfer up
  have oo := norm_refl g fo.1
  have wo : W o := ⟨cb_zero,oo,(side fo oo (lub_le s oa)).resolve_right
    (fun ⟨_,ub,bo⟩ => lub_absurd s bo (ub.2 o uo))⟩
  refine ⟨W,wo,?_,?_,⟨a,wa⟩,?_⟩
  · intro z wz
    exact ⟨wz.1,(lub_radial s).mpr ⟨cb_real s wz.1,wz.2.1,
      norm_strict_right g s.from_contact (wa.2 z wz) ae⟩⟩
  · intro z cz
    have fz := cb_real s cz
    rcases lub_cases h s fz fo with zo|oz
    · exact .inr (fun wz => lub_absurd s zo wz.2.1)
    rcases lub_cases h s fa fz with az|za
    · exact .inr (fun wz => lub_absurd s az (wa.2 z wz))
    rcases side fz oz za with below|⟨b,ub,bz⟩
    · exact .inl ⟨cz,oz,below⟩
    exact .inr (fun wz => lub_absurd s bz ((transfer ub).2 z wz))
  rintro ⟨z,bound,least⟩
  have oz := bound.2 o wo
  rcases side bound.1 oz (least a wa) with ⟨t,ut,zt⟩|⟨b,ub,bz⟩
  · apply p bound.1 (fix t ut) zt
    intro r cr zr rt
    have isW : W r := ⟨cr,norm_trans g s.from_contact oz (lub_le s zr),t,ut,rt⟩
    exact lub_absurd s zr (bound.2 r isW)
  exact lub_absurd s bz (least b (transfer ub))

/-- A countable family of finite sets cannot cover even the radial
    compact readings of a plane that passes the decided test. -/
theorem lub_dec_missed (h : rf_law Q e o) (s : Start Q e f o) (c : lub_decided Q e f o)
    (B : Nat → X → Prop) (fin : ∀ n, Batch (B n))
    (fixed : ∀ n z, B n z → Adjoint Q e f z z)
    (all : ∀ x z, Projective.quadrance Q e true o x z → ∃ n, B n z) : False := by
  obtain ⟨W,wo,inside,dec,bound,no⟩ := lub_dec_gap h s (lub_decided_dense h s c) B fin fixed all
  exact no (c W (fun z wz => (inside z wz).1) dec ⟨o,wo⟩ bound)

/-- Arbitrary point names, even when many name the same point. -/
theorem lub_dec_uncovered (h : rf_solution Q e K L) (c : lub_test K e)
    (S : Nat → X → Prop) (fin : ∀ n, Batch (S n)) : ¬ ∀ x, ∃ n, S n x := by
  intro all
  obtain ⟨Y,R,E,F,O,w⟩ := cx_source h
  obtain ⟨T,d,_,_,_,_,_,m,_⟩ := gp_frame_readings h w
  obtain ⟨o,a⟩ := d.right O
  let B := fun n z => ∃ x y, S n x ∧ T x y ∧ Projective.quadrance R E true O y z
  apply lub_dec_missed w.1 w.2.1 ((lub_test_frame w).mp c) B
  · intro n
    apply lub_rad_image d m a (fin n)
    intro x
    obtain ⟨z,t,g,only⟩ := metric_value w.2.1.1.spine w.2.1.from_contact O x
    exact ⟨z,⟨t,g⟩,fun w ⟨_,j⟩ => (only w _ j).1⟩
  · rintro _ _ ⟨_,_,_,_,_,g⟩
    exact (lub_rad_bounds w.2.1 g).1
  intro y z read
  obtain ⟨x,xy⟩ := d.right y
  obtain ⟨n,hx⟩ := all x
  exact ⟨n,x,y,hx,xy,read⟩

#print axioms lub_dec_separate
#print axioms lub_dec_gap
#print axioms lub_dec_missed
#print axioms lub_dec_uncovered
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
