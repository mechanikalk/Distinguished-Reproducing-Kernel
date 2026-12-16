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

variable {S : Nat → X → Prop} {i₀ j₀ : Nat}

/-- The order limit test with a strictly larger compact radial
    reading at every step. -/
def lim_strict (Q : X → X → Prop) (e f o : X) :=
  ∀ S : Nat → X → Prop, lim_sequence S →
    (∀ n z, S n z → ∃ x, Projective.quadrance Q e true o x z) →
    (∀ n z w, S n z → S (n+1) w → NormLess Q e z w) →
    ∃ a, lub_upper Q e f (fun z => ∃ n, S n z) a ∧
      ∀ b, lub_upper Q e f (fun z => ∃ n, S n z) b → NormBelow Q e f a b

theorem lim_scale_mono (s : Start Q e f o) (seq : lim_sequence S)
    (fixed : ∀ n z, S n z → Adjoint Q e f z z)
    (step : ∀ n z w, S n z → S (n+1) w → NormBelow Q e f z w)
    (le : i₀ ≤ j₀) (ix : S i₀ x) (jy : S j₀ y) : NormBelow Q e f x y := by
  have p := s.1.spine
  induction le generalizing y with
  | refl =>
    obtain ⟨_,_,single⟩ := seq i₀
    obtain rfl := (single _ jy).trans (single _ ix).symm
    exact norm_refl p (fixed _ _ ix).1
  | @step j _ ih =>
    obtain ⟨u,ju,_⟩ := seq j
    exact norm_trans p s.from_contact (ih ju) (step _ _ _ ju jy)

theorem lim_scale_lt (s : Start Q e f o)
    (sd : SquareValue Q e f d) (nd : ¬ Origin Q d)
    (xu : lub_int_coord Q e f a d x u) (yv : lub_int_coord Q e f a d y v)
    (lt : NormLess Q e x y) : NormLess Q e u v := by
  have le := (lub_int_compare s sd nd xu yv).mp (lub_le s lt)
  apply lub_lt s le
  intro eq
  apply lub_absurd s lt
  apply (lub_int_compare s sd nd yv xu).mpr
  subst v
  exact le

/-- An affine change of coordinates sends the first term to zero and
    one above a given bound to the unit. It preserves strict increase,
    so the radial test supplies a supremum in the new coordinates. -/
theorem lim_scale (s : Start Q e f o) (r : lim_strict Q e f o)
    (S : Nat → X → Prop) (seq : lim_sequence S)
    (fixed : ∀ n z, S n z → Adjoint Q e f z z)
    (step : ∀ n z w, S n z → S (n+1) w → NormLess Q e z w)
    (bound : ∃ b, lub_upper Q e f (fun z => ∃ n, S n z) b) :
    ∃ a, lub_upper Q e f (fun z => ∃ n, S n z) a ∧
      ∀ b, lub_upper Q e f (fun z => ∃ n, S n z) b → NormBelow Q e f a b := by
  have p := s.1.spine
  obtain ⟨a,ha,_⟩ := seq 0
  have fa := fixed _ _ ha
  obtain ⟨b,fb,upper⟩ := bound
  obtain ⟨d,z,sd,nd,bz,ao,ze⟩ := lub_int_window s fa fb (upper a ⟨0,ha⟩)
  let M := fun n y => Adjoint Q e f y y ∧ ∃ x, S n x ∧ lub_int_coord Q e f a d x y
  have runs : lim_sequence M := by
    intro n
    obtain ⟨x,nx,only⟩ := seq n
    have fx := fixed n x nx
    obtain ⟨y,fy,xy⟩ := lub_int_normalize s fa sd nd fx
    refine ⟨y,⟨fy,x,nx,xy⟩,?_⟩
    rintro w ⟨_,u,nu,uw⟩
    obtain rfl := only _ nu
    exact norm_antisymm p
      ((lub_int_compare s sd nd uw xy).mp (norm_refl p fx.1))
      ((lub_int_compare s sd nd xy uw).mp (norm_refl p fx.1))
  have read : ∀ n y, M n y → ∃ w, Projective.quadrance Q e true o w y := by
    rintro n y ⟨fy,x,nx,xy⟩
    have ax := lim_scale_mono s seq fixed (fun n z w a b => lub_le s (step n z w a b)) (Nat.zero_le n) ha nx
    exact (lub_radial s).mpr ⟨fy,lub_int_bounds s sd nd bz ao ze xy ax (upper x ⟨n,nx⟩)⟩
  have grow : ∀ n y w, M n y → M (n+1) w → NormLess Q e y w := by
    rintro n y w ⟨_,x,nx,xy⟩ ⟨_,u,nu,uw⟩
    exact lim_scale_lt s sd nd xy uw (step n x u nx nu)
  obtain ⟨v,hv,least⟩ := r M runs read grow
  obtain ⟨w,fw,wv⟩ := lub_int_restore s fa sd hv.1
  refine ⟨w,⟨fw,?_⟩,?_⟩
  · rintro x ⟨n,nx⟩
    obtain ⟨y,fy,xy⟩ := lub_int_normalize s fa sd nd (fixed _ _ nx)
    exact (lub_int_compare s sd nd xy wv).mpr (hv.2 y ⟨n,fy,x,nx,xy⟩)
  rintro t ⟨ft,ut⟩
  obtain ⟨l,fl,tl⟩ := lub_int_normalize s fa sd nd ft
  apply (lub_int_compare s sd nd wv tl).mpr
  apply least l
  refine ⟨fl,?_⟩
  rintro y ⟨n,_,x,nx,xy⟩
  exact (lub_int_compare s sd nd xy tl).mp (ut x ⟨n,nx⟩)

#print axioms lim_strict
#print axioms lim_scale_mono
#print axioms lim_scale_lt
#print axioms lim_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
