import ReturnLimitAvoid
import ReturnLimitScale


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

variable {S : Nat → X → Prop}

/-- A point that agrees with the whole sequence on the designated probes. -/
def lim_agrees (Q : X → X → Prop) (e o : X) (S : Nat → X → Prop) (U : X → Prop) (a : X) :=
  ∀ b, U b → lub_cap Q e o b →
    (NormTest Q e a b ↔ ∀ n z, S n z → NormTest Q e z b)

/-- On a plane covered by finite stages one can arrange that all probes
    read at stage n settle by reading n+1. A single returning value matching
    the answers for the whole plane is impossible. -/
theorem lim_break (h : rf_law Q e o) (s : Start Q e f o) (A : Nat → X → Prop)
    (fin : ∀ n, Batch (A n)) (all : ∀ x, ∃ n, A n x) :
    ∃ S : Nat → X → Prop, lim_sequence S ∧
      (∀ n z, S n z → ∃ x, Projective.quadrance Q e true o x z) ∧
      (∀ n z w, S n z → S (n+1) w → NormLess Q e z w) ∧
      (∀ n x b, A n x → Projective.quadrance Q e true o x b →
        ∀ m, n < m → ∀ z, S m z →
          (NormTest Q e z b ↔ ∀ j w, S j w → NormTest Q e w b)) ∧
      ¬ ∃ a, lub_cap Q e o a ∧ lim_agrees Q e o S (fun _ => True) a := by
  have p := s.1.spine
  have test := norm_test p s.from_contact
  let B := fun n z => ∃ x, A n x ∧ Projective.quadrance Q e true o x z
  have fixed : ∀ n z, B n z → Adjoint Q e f z z := by
    rintro _ _ ⟨_,_,_,g⟩
    exact (lub_rad_bounds s g).1
  obtain ⟨S,i,read,step,side,gap⟩ := lim_avoid h s B (fun n => lub_rad_batch s (fin n)) fixed
  have fix := fun n z x => ((lub_radial s).mp (read n z x)).1
  have mono := fun n z w x y => lub_le s (step n z w x y)
  refine ⟨S,i,read,step,?_,?_⟩
  · intro n x b nx q m lt z zm
    refine ⟨?_,fun u => u m z zm⟩
    intro zb j w wj
    rcases side n b ⟨x,nx,q⟩ with ⟨u,hu,bu⟩|⟨v,up,vb⟩
    · have uz := lim_scale_mono s i fix mono lt hu zm
      exact False.elim (lub_absurd s bu (norm_trans p s.from_contact uz ((test _ _).mp zb)))
    exact (test w b).mpr (norm_trans p s.from_contact (up.2 w ⟨j,wj⟩) (lub_le s vb))
  rintro ⟨a,ca,agree⟩
  obtain ⟨fa,_,ae⟩ := (lub_cap_iff h s).mp ca
  have bound : lub_upper Q e f (fun z => ∃ n, S n z) a := by
    have self := (agree a True.intro ca).mp ((test a a).mpr (norm_refl p fa.1))
    exact ⟨fa,fun z ⟨n,nz⟩ => (test z a).mp (self n z nz)⟩
  have least : ∀ b, lub_upper Q e f (fun z => ∃ n, S n z) b → NormBelow Q e f a b := by
    rintro b ⟨fb,ub⟩
    rcases lub_total h s fb (adjoint_unit p) with be|eb
    · obtain ⟨z,hz,_⟩ := i 0
      have ob := norm_trans p s.from_contact ((lub_radial s).mp (read 0 z hz)).2.1 (ub z ⟨0,hz⟩)
      have cb := (lub_cap_iff h s).mpr ⟨fb,ob,be⟩
      exact (test a b).mp ((agree b True.intro cb).mpr fun j w jw => (test w b).mpr (ub w ⟨j,jw⟩))
    exact norm_trans p s.from_contact ae eb
  obtain ⟨⟨x,q⟩,miss⟩ := gap a bound least
  obtain ⟨n,nx⟩ := all x
  exact miss n ⟨x,nx,q⟩

#print axioms lim_agrees
#print axioms lim_break
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
