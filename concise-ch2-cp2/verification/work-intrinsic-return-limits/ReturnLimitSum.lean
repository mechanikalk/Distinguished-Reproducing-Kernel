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

variable {S A : Nat → X → Prop}

theorem lim_plus (s : Start Q e f o) (fx : Adjoint Q e f x x)
    (fv : Adjoint Q e f v v) (a : Plus Q e f x y z) (b : Plus Q e f u v w)
    (xu : NormBelow Q e f x u) :
    (NormBelow Q e f y v → NormBelow Q e f z w) ∧ (NormLess Q e y v → NormLess Q e z w) := by
  have p := s.1.spine
  have g := Seed.moves p.incidence p.moves
  obtain ⟨_,xv⟩ := g.sum_exists p.origin fx.1 fv.1
  have le := (norm_add_iff p (g.commute p.origin xv) (g.commute p.origin b)).mpr xu
  exact ⟨fun l => norm_trans p s.from_contact ((norm_add_iff p a xv).mpr l) le,
    fun l => norm_strict_left p s.from_contact ((lub_add_shift s a xv).mpr l) le⟩

/-- If A and S+A have least upper bounds, subtract to recover the
    bound of S. Only pointwise sums are required. -/
theorem lim_subtract (s : Start Q e f o)
    (i : lim_sequence S) (j : lim_sequence A)
    (fi : ∀ n z, S n z → Adjoint Q e f z z)
    (fj : ∀ n z, A n z → Adjoint Q e f z z)
    (si : ∀ n z w, S n z → S (n+1) w → NormBelow Q e f z w)
    (sj : ∀ n z w, A n z → A (n+1) w → NormBelow Q e f z w)
    (ua : lub_upper Q e f (fun z => ∃ n, A n z) a)
    (la : ∀ b, lub_upper Q e f (fun z => ∃ n, A n z) b → NormBelow Q e f a b)
    (ur : lub_upper Q e f (fun z => ∃ n x y, S n x ∧ A n y ∧ Plus Q e f x y z) r)
    (lr : ∀ b, lub_upper Q e f (fun z => ∃ n x y, S n x ∧ A n y ∧ Plus Q e f x y z) b →
      NormBelow Q e f r b) :
    ∃ c, lub_upper Q e f (fun z => ∃ n, S n z) c ∧
      ∀ b, lub_upper Q e f (fun z => ∃ n, S n z) b → NormBelow Q e f c b := by
  have p := s.1.spine
  have g := Seed.moves p.incidence p.moves
  obtain ⟨c,ac⟩ := g.solve p.origin ua.1.1 ur.1.1
  refine ⟨c,⟨norm_fixed_gap p ua.1 ur.1 ac,?_⟩,?_⟩
  · rintro x ⟨n,nx⟩
    have fx := fi n x nx
    obtain ⟨b,xb⟩ := g.solve p.origin fx.1 ur.1.1
    obtain ⟨_,xa⟩ := g.sum_exists p.origin fx.1 ua.1.1
    apply (norm_add_iff p (g.commute p.origin xa) ac).mp
    refine (norm_add_iff p xa xb).mpr (la b ⟨norm_fixed_gap p fx ur.1 xb,?_⟩)
    rintro y ⟨m,my⟩
    obtain ⟨u,hu,_⟩ := i (n+m)
    obtain ⟨v,hv,_⟩ := j (n+m)
    obtain ⟨z,xy⟩ := g.sum_exists p.origin fx.1 (fj _ _ my).1
    obtain ⟨w,uv⟩ := g.sum_exists p.origin (fi _ _ hu).1 (fj _ _ hv).1
    have step := (lim_plus s fx (fj _ _ hv) xy uv
      (lim_scale_mono s i fi si (Nat.le_add_right n m) nx hu)).1
      (lim_scale_mono s j fj sj (Nat.le_add_left m n) my hv)
    exact (norm_add_iff p xy xb).mp
      (norm_trans p s.from_contact step (ur.2 w ⟨n+m,u,v,hu,hv,uv⟩))
  rintro b ⟨fb,ub⟩
  obtain ⟨z,ba⟩ := g.sum_exists p.origin fb.1 ua.1.1
  apply (norm_add_iff p ac (g.commute p.origin ba)).mp
  refine lr z ⟨fb.add p ua.1 ba ba,?_⟩
  rintro _ ⟨n,x,y,hx,hy,xy⟩
  exact (lim_plus s (fi n x hx) ua.1 xy ba (ub x ⟨n,hx⟩)).1 (ua.2 y ⟨n,hy⟩)

#print axioms lim_plus
#print axioms lim_subtract
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
