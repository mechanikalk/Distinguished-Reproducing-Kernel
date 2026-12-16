import ReturnLimitProfiles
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

/-- A largest reading at each stage is a strictly increasing sequence
    in a frame. Its least upper bound reproduces the upper comparisons. -/
theorem lim_reproduce (h : rf_law Q e o) (s : Start Q e f o) (r : lim_strict Q e f o) :
    lim_profile Q e o := by
  intro S read top _ grow
  have p := s.1.spine
  have test := norm_test p s.from_contact
  let A := fun n z => S n z ∧ ∀ w, S n w → NormTest Q e w z
  have runs : lim_sequence A := by
    intro n
    obtain ⟨z,t,ub⟩ := top n
    refine ⟨z,⟨t,ub⟩,?_⟩
    rintro w ⟨u,v⟩
    exact norm_antisymm p ((test w z).mp (ub w u)) ((test z w).mp (v z t))
  have step : ∀ n z w, A n z → A (n+1) w → NormLess Q e z w := by
    intro n z w hz hw
    obtain ⟨u,su,lt⟩ := grow n
    have fz := ((lub_radial s).mp (read n z hz.1)).1
    have fw := ((lub_radial s).mp (read _ w hw.1)).1
    apply (lub_cases h s fz fw).resolve_right
    exact fun wz => lt z hz.1 ((test u z).mpr
      (norm_trans p s.from_contact ((test u w).mp (hw.2 u su)) wz))
  obtain ⟨a,up,least⟩ := r A runs (fun n z hz => read n z hz.1) step
  obtain ⟨t,ht,_⟩ := runs 0
  have oa := norm_trans p s.from_contact ((lub_radial s).mp (read 0 t ht.1)).2.1
    (up.2 t ⟨0,ht⟩)
  have ae : NormBelow Q e f a e := by
    refine least e ⟨adjoint_unit p,?_⟩
    rintro z ⟨n,hz⟩
    exact lub_le s ((lub_radial s).mp (read n z hz.1)).2.2
  refine ⟨a,(lub_cap_iff h s).mpr ⟨up.1,oa,ae⟩,?_⟩
  intro b cb
  constructor
  · intro ab n z sz
    obtain ⟨w,hw,_⟩ := runs n
    have za := norm_trans p s.from_contact ((test z w).mp (hw.2 z sz)) (up.2 w ⟨n,hw⟩)
    exact (test z b).mpr (norm_trans p s.from_contact za ((test a b).mp ab))
  intro ub
  refine (test a b).mpr (least b ⟨((lub_cap_iff h s).mp cb).1,?_⟩)
  rintro z ⟨n,hz⟩
  exact (test z b).mp (ub n z hz.1)

/-- Retain all earlier readings. Passing to finite prefixes preserves
    the answers to all upper comparisons. -/
theorem lim_prefix (s : Start Q e f o) (S : Nat → X → Prop)
    (seq : lim_sequence S) (read : ∀ n z, S n z → ∃ x, Projective.quadrance Q e true o x z)
    (step : ∀ n z w, S n z → S (n+1) w → NormLess Q e z w) :
    ∃ A : Nat → X → Prop,
      (∀ n z, A n z → ∃ x, Projective.quadrance Q e true o x z) ∧
      (∀ n, ∃ z, A n z ∧ ∀ w, A n w → NormTest Q e w z) ∧
      (∀ n z, A n z → A (n+1) z) ∧
      (∀ n, ∃ z, A (n+1) z ∧ ∀ w, A n w → ¬ NormTest Q e z w) ∧
      ∀ b, (∀ n z, A n z → NormTest Q e z b) ↔ (∀ n z, S n z → NormTest Q e z b) := by
  have p := s.1.spine
  have test := norm_test p s.from_contact
  have fix := fun n x hx => ((lub_radial s).mp (read n x hx)).1
  let A := fun (n : Nat) z => ∃ j, j ≤ n ∧ S j z
  have top : ∀ n, ∃ z, A n z ∧ ∀ w, A n w → NormTest Q e w z := by
    intro n
    obtain ⟨z,nz,_⟩ := seq n
    refine ⟨z,⟨n,Nat.le_refl n,nz⟩,?_⟩
    rintro w ⟨k,le,kw⟩
    exact (test w z).mpr (lim_scale_mono s seq fix
      (fun _ _ _ i j => lub_le s (step _ _ _ i j)) le kw nz)
  have grow : ∀ n, ∃ z, A (n+1) z ∧ ∀ w, A n w → ¬ NormTest Q e z w := by
    intro n
    obtain ⟨z,hz,_⟩ := seq (n+1)
    obtain ⟨v,hv,_⟩ := seq n
    refine ⟨z,⟨n+1,Nat.le_refl _,hz⟩,?_⟩
    rintro w ⟨k,le,kw⟩ zw
    have wv := lim_scale_mono s seq fix (fun _ _ _ i j => lub_le s (step _ _ _ i j)) le kw hv
    exact lub_absurd s (step n v z hv hz) (norm_trans p s.from_contact ((test _ _).mp zw) wv)
  have keep : ∀ n z, A n z → A (n+1) z := by
    rintro _ _ ⟨k,le,t⟩
    exact ⟨k,Nat.le.step le,t⟩
  have val : ∀ n z, A n z → ∃ x, Projective.quadrance Q e true o x z := by
    rintro _ _ ⟨k,_,t⟩
    exact read k _ t
  exact ⟨A,val,top,keep,grow,fun _ =>
    ⟨fun ok n z t => ok n z ⟨n,Nat.le_refl n,t⟩,fun ok _ z ⟨i,_,iz⟩ => ok i z iz⟩⟩

/-- Conversely apply the comparison requirement to all finite prefixes.
    The equality of the upper tests forces the ordinary order bound. -/
theorem lim_profile_iff (h : rf_law Q e o) (s : Start Q e f o) :
    lim_profile Q e o ↔ lim_strict Q e f o := by
  refine ⟨?_,lim_reproduce h s⟩
  intro pr S seq read step
  have p := s.1.spine
  have test := norm_test p s.from_contact
  obtain ⟨A,val,top,keep,grow,same⟩ := lim_prefix s S seq read step
  obtain ⟨a,ca,eq⟩ := pr A val top keep grow
  obtain ⟨fa,_,ae⟩ := (lub_cap_iff h s).mp ca
  have all := (eq a ca).mp ((test _ _).mpr (norm_refl p fa.1))
  refine ⟨a,⟨fa,?_⟩,?_⟩
  · rintro z ⟨n,hz⟩
    exact (test _ _).mp ((same a).mp all n z hz)
  rintro b ⟨fb,ub⟩
  rcases lub_total h s fb (adjoint_unit p) with be|eb
  · obtain ⟨z,hz,_⟩ := seq 0
    have ob := norm_trans p s.from_contact ((lub_radial s).mp (read 0 z hz)).2.1 (ub z ⟨0,hz⟩)
    apply (test _ _).mp
    apply (eq b ((lub_cap_iff h s).mpr ⟨fb,ob,be⟩)).mpr
    apply (same b).mpr
    intro i z iz
    exact (test _ _).mpr (ub z ⟨i,iz⟩)
  exact norm_trans p s.from_contact ae eb

#print axioms lim_reproduce
#print axioms lim_prefix
#print axioms lim_profile_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
