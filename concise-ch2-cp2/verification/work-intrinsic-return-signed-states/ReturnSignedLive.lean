import ReturnSignedThaw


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
variable {E F O I J : Y} {U : X → Prop} {V W : X → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}

/-- A product bound b below one would shift every member of the first
    cut by the positive amount (1-b) times a live member. Such a shift
    would give a single upper bound for the unit marks. -/
theorem sd_recip_least (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (u : mc_pos Q e f o U) (live : pm_live Q e o U)
    (top : lub_upper Q e f (pm_raw Q e f o U (pm_reciprocal Q e f o U)) b) :
    NormBelow Q e f e b := by
  have p := s.1.spine
  rcases lub_cases h s top.1 (adjoint_unit p) with be|eb
  · obtain ⟨d,sd,add⟩ := lub_le s be
    have od := hr_gap_pos s be add
    have fd := norm_square_fixed p sd
    obtain ⟨l,ul,ol⟩ := id live
    obtain ⟨w,dl⟩ := p.product fd.1 (mc_fixed u.1 ul).1
    have nw := p.product_nonzero (lub_live s od) (lub_live s ol) dl
    have ow := pm_nonneg s (lub_le s od) (lub_le s ol) dl
    apply False.elim
    apply sd_no_shift s nh u.1 (lub_lt s ow (fun eq => nw (eq ▸ p.origin)))
    intro x y ux xw
    refine (u.1.2.2 y).mpr
      ⟨(mc_fixed u.1 ux).add p (mc_right s (adjoint_zero p) ow) xw xw,?_⟩
    intro a ua
    obtain ⟨c,ba⟩ := p.product top.1.1 ua.1.1
    obtain ⟨t,da⟩ := p.product fd.1 ua.1.1
    have xc := (pm_recip_scale h s u live top ua ba).2 x ux
    have wt := norm_mul p (unit_central (cx_ab s)) sd dl da (ua.2 l ul)
    exact positive_below_add p s.from_contact xc wt xw (p.right_dist add ba da (p.unit_left ua.1.1))
  exact eb

theorem sd_recip_exact (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (u : mc_pos Q e f o U) (live : pm_live Q e o U) :
    pm_mul Q e f o U (pm_reciprocal Q e f o U) z ↔ mc_point Q e f e z := by
  have p := s.1.spine
  constructor
  · exact fun val => val.2 e (pm_recip_unit s)
  exact fun ze => ⟨mc_left s (adjoint_unit p) ze,fun _ top =>
    norm_trans p s.from_contact ze (sd_recip_least h s nh u live top)⟩

theorem sd_live_inverse (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (u : mc_pos Q e f o U) (live : pm_live Q e o U) :
    ∃ V, mc_pos Q e f o V ∧ pm_live Q e o V ∧
      ∀ z, pm_mul Q e f o U V z ↔ mc_point Q e f e z :=
  ⟨pm_reciprocal Q e f o U,pm_recip_pos s u live,pm_recip_live s u live,
    fun _ => sd_recip_exact h s nh u live⟩

/-- The additive hull of the marks is idempotent under addition whenever
    it is bounded. The upper comparison of each raw sum is already
    tested at a mark. -/
theorem sd_mark_double (s : Start Q e f o)
    (bound : lub_upper Q e f (Projective.Mark Q e) b) :
    ∀ x, mc_sum Q e f (mc_hull Q e f (Projective.Mark Q e))
      (mc_hull Q e f (Projective.Mark Q e)) x ↔ mc_hull Q e f (Projective.Mark Q e) x := by
  have p := s.1.spine
  have fixed : ∀ i, Projective.Mark Q e i → Adjoint Q e f i i :=
    fun _ mi => mark_fixed p mi
  intro x
  constructor
  · intro sum
    refine ⟨sum.1,fun t top => sum.2 t ((mc_sum_raw_upper s fixed fixed).mpr ⟨top.1,?_⟩)⟩
    rintro z ⟨a,c,ma,mc,ac⟩
    exact top.2 z (mark_add p ma mc ac)
  intro ux
  have u := (sd_mark_freeze s bound).1
  exact mc_sum_intro s u.1 u.1 ux u.2
    ((Seed.moves p.incidence p.moves).plus_zero ux.1.1 p.origin)

/-- Multiplication by an inverse would carry U + U = U into 1 + 1 = 1. -/
theorem sd_double_obstruction (h : rf_law Q e o) (s : Start Q e f o)
    (u : mc_pos Q e f o U) (v : mc_pos Q e f o V)
    (twice : ∀ x, mc_sum Q e f U U x ↔ U x)
    (inv : ∀ x, pm_mul Q e f o U V x ↔ mc_point Q e f e x) : False := by
  have fe := adjoint_unit s.1.spine
  have eq : Plus Q e f e e e := by
    apply (mc_sum_point_iff s fe fe fe).mpr
    intro x
    exact (pm_sum_congr inv inv x).symm.trans ((pm_distrib h s u u v).symm.trans
      ((pm_congr twice (fun _ => Iff.rfl) x).trans (inv x)))
  exact lub_absurd s (hr_raise s eq) (norm_refl s.1.spine fe.1)

/-- Even a right inverse for every positively witnessed cut excludes
    a single scalar bounding all the marks. -/
theorem sd_live_iff (h : rf_law Q e o) (s : Start Q e f o) :
    hr_unbounded Q e f ↔
      ∀ U, mc_pos Q e f o U → pm_live Q e o U →
        ∃ V, mc_pos Q e f o V ∧ ∀ x, pm_mul Q e f o U V x ↔ mc_point Q e f e x := by
  constructor
  · intro nh U u live
    obtain ⟨V,v,_,inv⟩ := sd_live_inverse h s nh u live
    exact ⟨V,v,inv⟩
  intro all b fb up
  have bound : lub_upper Q e f (Projective.Mark Q e) b := ⟨fb,up⟩
  have u := (sd_mark_freeze s bound).1
  obtain ⟨V,v,inv⟩ := all _ u ⟨e,mc_in (adjoint_unit s.1.spine) (hr_unit s),lub_unit_positive s⟩
  exact sd_double_obstruction h s u v (sd_mark_double s bound) inv

/-- A nonnegative cut has an inverse exactly when it contains a positive
    member. The same construction gives the left inverse and uniqueness. -/
theorem sd_live_inverse_iff (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (u : mc_pos Q e f o U) :
    pm_live Q e o U ↔ ∃ V, mc_pos Q e f o V ∧
      (∀ x, pm_mul Q e f o U V x ↔ mc_point Q e f e x) ∧
      (∀ x, pm_mul Q e f o V U x ↔ mc_point Q e f e x) ∧
      ∀ W, mc_pos Q e f o W → (∀ x, pm_mul Q e f o U W x ↔ mc_point Q e f e x) →
        ∀ x, W x ↔ V x := by
  constructor
  · intro live
    obtain ⟨V,v,_,inv⟩ := sd_live_inverse h s nh u live
    refine ⟨V,v,inv,fun x => (pm_comm s).trans (inv x),?_⟩
    intro W w other x
    exact (pm_undo h s u w v inv).symm.trans
      ((pm_congr (fun _ => Iff.rfl) other x).trans (pm_one h s v))
  rintro ⟨V,v,inv,_⟩
  exact pm_witness s u v ((inv e).mpr (norm_refl s.1.spine (adjoint_unit s.1.spine).1))

theorem sd_live_single (h : rf_law Q e o) (s : Start Q e f o) :
    hr_single Q e o ↔
      ∀ U, mc_pos Q e f o U → pm_live Q e o U →
        ∃ V, mc_pos Q e f o V ∧ ∀ x, pm_mul Q e f o U V x ↔ mc_point Q e f e x :=
  (hr_single_iff h s).trans (sd_live_iff h s)

#print axioms sd_recip_least
#print axioms sd_recip_exact
#print axioms sd_live_inverse
#print axioms sd_mark_double
#print axioms sd_double_obstruction
#print axioms sd_live_iff
#print axioms sd_live_inverse_iff
#print axioms sd_live_single
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
