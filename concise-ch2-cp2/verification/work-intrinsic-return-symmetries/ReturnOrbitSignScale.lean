import ReturnOrbitSignGlobal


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
variable {x' y' z' w' u' v' : X}

/-- The same sign governs the entire projective pairing. -/
theorem ro_sign_pairing (p : Spine Q e f o) {s : Bool} (h : ro_sign_exact Q D s)
    (dx : D x x') (dy : D y y')
    (l : Projective.pairing Q e x y a) (r : Projective.pairing Q e x' y' b) :
    if s then a=b else Adjoint Q e f a b := by
  cases s
  · exact pair_hermitian p ((probe_pair p (h dx dy) a).mp l) r
  exact (probe_equal p l r).mp (h dx dy)

/-- Recover scalar multiplication against every image point. -/
theorem ro_sign_test_scale (p : Spine Q e f o) (ab : Abelian Q e f)
    {s : Bool} (h : ro_sign_exact Q D s) (dx : D x x') (dy : D y y') (dw : D w w')
    (sc : ProjectiveScale Q e a x y) (ad : if s then a=b else Adjoint Q e f a b)
    (tc : ProjectiveScale Q e b x' u) : SameProbes Q y' w' u w' := by
  obtain ⟨c,_,xw,_⟩ := pair_value p x w
  obtain ⟨d,prod⟩ := p.product sc.1 xw.1
  have yw := scale_pairing_left p sc xw prod
  cases s
  · change Adjoint Q e f a b at ad
    obtain ⟨v,k⟩ := scale_full p sc.1 w'
    have vu := scale_pairing_left p k ((probe_pair p (h dx dw) c).mp xw) prod
    have wu := (scalar_adjoint p ab ad k tc d).mp vu
    exact ro_sign_flip p ((probe_equal p ((probe_pair p (h dy dw) d).mp yw) wu).mpr rfl)
  change a=b at ad
  subst b
  have uw := scale_pairing_left p tc ((probe_pair p (h dx dw) c).mp xw) prod
  exact (probe_equal p ((probe_pair p (h dy dw) d).mp yw) uw).mpr rfl

theorem ro_sign_test_zero (p : Spine Q e f o) (sum : IntrinsicSum Q u d y)
    (h : SameProbes Q y w u w) : Projective.pairing Q e w d o := by
  have op := Seed.moves p.incidence p.moves
  obtain ⟨_,_,uw,_⟩ := pair_value p u w
  obtain ⟨_,_,dw,_⟩ := pair_value p d w
  obtain ⟨_,s⟩ := op.sum_exists p.origin uw.1 dw.1
  obtain rfl := (probe_equal p (add_first p sum uw dw s) uw).mp h
  exact square_zero_flip p (op.cancel p.origin s (op.plus_zero uw.1 p.origin) ▸ dw)

/-- The two choices force linear or conjugate-linear scaling, including
    for correspondences whose range need not be the whole state. -/
theorem ro_sign_scale (p : Spine Q e f o) (ab : Abelian Q e f)
    {s : Bool} (h : ro_sign_exact Q D s) (dx : D x x') (dy : D y y')
    (sc : ProjectiveScale Q e a x y) (ad : if s then a=b else Adjoint Q e f a b) :
    ProjectiveScale Q e b x' y' := by
  have rb : Radial Q e b := by
    cases s
    · change Adjoint Q e f a b at ad
      exact ad.1
    change a=b at ad
    exact ad ▸ sc.1
  obtain ⟨u,tc⟩ := scale_full p rb x'
  obtain ⟨d,sum⟩ := nr_probe_chord p y' u
  have ort {w w' : X} (dw : D w w') := ro_sign_test_zero p sum
    (ro_sign_test_scale p ab h dx dy dw sc ad tc)
  have ud := scale_pairing_left p tc (ort dx) (p.times_zero_right rb)
  have row := nr_probe_separate p sum (ort dy) ud
  obtain ⟨_,T,w,k,i,j,t⟩ := tc
  exact ⟨rb,T,w,k,i,j,fun z => (t z).trans (row z).symm⟩

/-- Every correspondence obeying the two echoes is semilinear with
    one of the two recovered scalar actions. -/
theorem ro_sign_semilinear (du : Partners K L e f o) (h : ∃ a b s t, K a b s ∧ K b a t ∧ s ≠ t)
    (m : ro_sign_motion K L D) :
    (∀ {a x y u v}, D x u → D y v → ProjectiveScale (Links K) e a x y →
      ProjectiveScale (Links K) e a u v) ∨
    (∀ {a b x y u v}, D x u → D y v → ProjectiveScale (Links K) e a x y →
      Adjoint (Links K) e f a b → ProjectiveScale (Links K) e b u v) := by
  obtain ⟨p,_,ab,_⟩ := geometry (datum_returns_at du.1)
  rcases (ro_sign_global du h m).1 with g|g
  · left
    intro a x y u v dx dy sc
    exact ro_sign_scale p ab g dx dy sc rfl
  right
  intro a b x y u v dx dy sc ad
  exact ro_sign_scale p ab g dx dy sc ad

/-- A square preserves ordered readings even before the asymmetric
    witness is recovered. The two inputs and their images form a rectangle. -/
theorem ro_sign_twice (du : Partners K L e f o) (m : ro_sign_motion K L D)
    (dx : Chain D D x u) (dy : Chain D D y v) : SameProbes (Links K) x y u v := by
  obtain ⟨a,xa,au⟩ := dx
  obtain ⟨b,yb,bv⟩ := dy
  rcases ro_sign_rectangle du m xa au yb bv with g|g
  · exact fun T d => (g.1 T d).trans (g.2 T d)
  have h := ro_sign_flip (datum_returns_at du.1).spine g.2
  exact fun T d => (g.1 T d).trans (h T d)

/-- Start with the one-table datum. The partner, marks, and unique
    global sign controlling both pairing and scaling are all conclusions. -/
theorem ro_sign_solution (d : cl_datum K) :
    ∃ L e f o, Partners K L e f o ∧ nx_return K L ∧
      ∀ D, ro_sign_motion K L D → ∃ s : Bool, ro_sign_exact (Links K) D s ∧
        (∀ t, ro_sign_exact (Links K) D t → t=s) ∧
        (∀ {x y z u v w}, D x u → D y v → D z w →
          IntrinsicSum (Links K) x y z → IntrinsicSum (Links K) u v w) ∧
        (∀ {x y u v a b}, D x u → D y v →
          Projective.pairing (Links K) e x y a → Projective.pairing (Links K) e u v b →
          if s then a=b else Adjoint (Links K) e f a b) ∧
        (∀ {x y u v a b}, D x u → D y v → ProjectiveScale (Links K) e a x y →
          (if s then a=b else Adjoint (Links K) e f a b) → ProjectiveScale (Links K) e b u v) := by
  obtain ⟨L,e,f,o,du,h⟩ := nx_exact.mp d
  refine ⟨L,e,f,o,du,h,?_⟩
  intro D m
  obtain ⟨p,_,ab,_⟩ := geometry (datum_returns_at du.1)
  have r := datum_returns_at du.1
  have prod := (sy_expand r ((sy_table_iff r).mpr ((nx_full du).mp h))).1
  obtain ⟨cases',ne⟩ := ro_sign_global du (ro_sign_witness r prod) m
  have pick : ∃ s : Bool, ro_sign_exact (Links K) D s ∧
      ∀ t, ro_sign_exact (Links K) D t → t=s := by
    rcases cases' with g|g
    · refine ⟨true,g,?_⟩
      intro t k
      cases t
      · exact (ne ⟨g,k⟩).elim
      rfl
    refine ⟨false,g,?_⟩
    intro t k
    cases t
    · rfl
    exact (ne ⟨k,g⟩).elim
  obtain ⟨s,g,one⟩ := pick
  exact ⟨s,g,one,fun x y z => ro_sign_sum du m x y z,
    fun x y => ro_sign_pairing p g x y,fun x y sc ad => ro_sign_scale p ab g x y sc ad⟩

#print axioms ro_sign_pairing
#print axioms ro_sign_test_scale
#print axioms ro_sign_test_zero
#print axioms ro_sign_scale
#print axioms ro_sign_semilinear
#print axioms ro_sign_twice
#print axioms ro_sign_solution
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

