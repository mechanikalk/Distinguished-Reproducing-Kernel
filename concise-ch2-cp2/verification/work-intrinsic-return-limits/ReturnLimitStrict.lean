import ReturnLimitSum
import ReturnLimitAvoid
import ReturnLimitLogic
import ReturnLimitBounds
import ReturnLimitRecover
import ReturnLimitListing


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

/-- Strict growth is enough. Add one strictly rising sequence to a
    weakly rising one, take the two bounds, then subtract the first. -/
theorem lim_weaken (h : rf_law Q e o) (s : Start Q e f o)
    (r : lim_strict Q e f o) : lim_rise Q e f o := by
  intro S i m si
  have p := s.1.spine
  have g := Seed.moves p.incidence p.moves
  obtain ⟨A,j,l,sj,_,_⟩ := lim_avoid h s (fun _ z => z=o)
    (fun _ => Release.single o) (fun _ _ eq => eq.symm ▸ adjoint_zero p)
  have fi := fun n z u => ((lub_radial s).mp (m n z u)).1
  have fj := fun n z u => ((lub_radial s).mp (l n z u)).1
  obtain ⟨a,ua,la⟩ := r A j l sj
  let W := fun n z => ∃ x y, S n x ∧ A n y ∧ Plus Q e f x y z
  have seq : lim_sequence W := by
    intro n
    obtain ⟨x,hx,px⟩ := i n
    obtain ⟨y,hy,py⟩ := j n
    obtain ⟨z,xy⟩ := g.sum_exists p.origin (fi n x hx).1 (fj n y hy).1
    refine ⟨z,⟨x,y,hx,hy,xy⟩,?_⟩
    rintro _ ⟨u,v,hu,hv,uv⟩
    obtain rfl := px u hu
    obtain rfl := py v hv
    exact g.single p.origin uv xy
  have fix : ∀ n z, W n z → Adjoint Q e f z z := by
    rintro n _ ⟨x,y,hx,hy,xy⟩
    exact (fi n x hx).add p (fj n y hy) xy xy
  have step : ∀ n z w, W n z → W (n+1) w → NormLess Q e z w := by
    rintro n _ _ ⟨x,y,hx,hy,xy⟩ ⟨u,v,hu,hv,uv⟩
    exact (lim_plus s (fi n x hx) (fj _ v hv) xy uv (si _ _ _ hx hu)).2 (sj _ _ _ hy hv)
  have fe := adjoint_unit p
  obtain ⟨b,ea⟩ := g.sum_exists p.origin fe.1 ua.1.1
  have upper : lub_upper Q e f (fun z => ∃ n, W n z) b := by
    refine ⟨fe.add p ua.1 ea ea,?_⟩
    rintro _ ⟨n,x,y,hx,hy,xy⟩
    have xe := lub_le s ((lub_radial s).mp (m n x hx)).2.2
    exact (lim_plus s (fi n x hx) ua.1 xy ea xe).1 (ua.2 y ⟨n,hy⟩)
  obtain ⟨u,up,least⟩ := lim_scale s r W seq fix step ⟨b,upper⟩
  exact lim_subtract s i j fi fj si (fun _ _ _ x y => lub_le s (sj _ _ _ x y)) ua la up least

theorem lim_decided_logic (h : rf_law Q e o) (s : Start Q e f o) (c : lub_decided Q e f o) :
    lim_wlpo := by
  obtain ⟨D,d⟩ := lim_codes h s
  exact lim_logic h s c d

theorem lim_equivalence (h : rf_law Q e o) (s : Start Q e f o) :
    lim_strict Q e f o ↔ lub_decided Q e f o := by
  constructor
  · intro r
    obtain ⟨D,d⟩ := lim_codes h s
    exact lim_from_rise h s d (lim_weaken h s r)
  intro c S i m _
  apply lim_bounds h s c (lim_decided_logic h s c) S i
  · exact fun n z a => ((lub_radial s).mp (m n z a)).1
  refine ⟨e,adjoint_unit s.1.spine,?_⟩
  rintro z ⟨n,a⟩
  exact lub_le s ((lub_radial s).mp (m n z a)).2.2

theorem lim_rise_iff (h : rf_law Q e o) (s : Start Q e f o) :
    lim_rise Q e f o ↔ lim_strict Q e f o :=
  ⟨fun r S i m u => r S i m (fun n z w a b => lub_le s (u n z w a b)),lim_weaken h s⟩

#print axioms lim_weaken
#print axioms lim_decided_logic
#print axioms lim_equivalence
#print axioms lim_rise_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
