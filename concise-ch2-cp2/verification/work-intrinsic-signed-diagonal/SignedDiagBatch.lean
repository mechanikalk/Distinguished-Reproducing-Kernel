import SignedDiagGap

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
open NativeIncidencePlane (Power)

open Positive ScriptSign
open ReversalAxis


variable {S : X → Prop}

/-- Once every norm can be compared with the unit, every finite
    nonempty sample has an attained maximum in the five-cell order. -/
theorem sd_batch_max (r : ReturnsAt K e f o) (cov : UnitCoverage (Links K))
    (fs : Batch S) (live : ∃ x, S x) :
    ∃ m, S m ∧ ∀ x, S x → Range.Precedes K x m := by
  obtain ⟨p,anc,ab,_⟩ := geometry r
  have cmp := (unit_coverage_iff p anc ab).mp cov
  have order (x y : X) : Range.Precedes K x y ∨ Range.Precedes K y x := by
    obtain ⟨a,_,xx,_⟩ := pair_value p x x
    obtain ⟨b,_,yy,_⟩ := pair_value p y y
    rcases cmp a b (diagonal_square p anc xx) (diagonal_square p anc yy) with le|ge
    · exact .inl ((Range.radius_iff r xx yy).mpr le)
    exact .inr ((Range.radius_iff r yy xx).mpr ge)
  obtain ⟨U,ind,eq⟩ := fs
  have choice : (∀ x, ¬ U x) ∨ ∃ m, U m ∧ ∀ x, U x → Range.Precedes K x m := by
    refine ind (fun V => (∀ x, ¬ V x) ∨ ∃ m, V m ∧ ∀ x, V x → Range.Precedes K x m)
      (.inl (fun _ h => h)) ?_
    intro V a ih
    right
    rcases ih with none|⟨m,vm,top⟩
    · refine ⟨a,.inr rfl,?_⟩
      rintro x (vx|rfl)
      · exact (none x vx).elim
      exact Range.reflexive r _
    rcases order a m with am|ma
    · refine ⟨m,.inl vm,?_⟩
      rintro x (vx|rfl)
      · exact top x vx
      exact am
    refine ⟨a,.inr rfl,?_⟩
    rintro x (vx|rfl)
    · exact Range.chain r (top x vx) ma
    exact Range.reflexive r _
  rcases choice with none|⟨m,um,top⟩
  · obtain ⟨x,sx⟩ := live
    exact (none x ((eq x).mp sx)).elim
  exact ⟨m,(eq m).mpr um,fun x sx => top x ((eq x).mp sx)⟩

/-- Simultaneous consequences of the maximum. Its diagonal is a
    fresh maximum of the entire next step and one attained thermal
    cutoff sees every old member in every exact reply. -/
theorem sd_batch_extend (r : ReturnsAt K e f o) (cov : UnitCoverage (Links K))
    (fs : Batch S) (live : ∃ x, S x) :
    ∃ m d, S m ∧ K m m d ∧ ¬ S d ∧
      (∀ z, Growth.Step K S z → Range.Precedes K z d) ∧
      (∀ x, S x → History.Visible K e f d x) ∧
      ∀ L, FullReply K L → Agree K L ∧ L m m d := by
  obtain ⟨m,sm,top⟩ := sd_batch_max r cov fs live
  obtain ⟨d,_,row,_⟩ := Release.rises r m
  have high := (Range.transport r row).mpr top
  refine ⟨m,d,sm,row,fun sd => Range.escape r sd high,high,(Range.recovered r row).mpr top,?_⟩
  intro L reply
  have agree := MatchesAll.same (datum_full r.datum) reply
  exact ⟨agree,(agree _ _ _).mp row⟩

/-- A maximum in the new state need not be specified as a diagonal.
    For a perpendicular pair the two mixed cells are unit readings
    and cannot defeat both diagonals. -/
theorem sd_batch_pair (r : ReturnsAt K e f o) (xy : K x y e)
    (step : ∃ d, Growth.Step K (fun z => z=x ∨ z=y) d ∧
      ∀ z, Growth.Step K (fun z => z=x ∨ z=y) z → Range.Precedes K z d) :
    Range.Precedes K x y ∨ Range.Precedes K y x := by
  let A := fun z => z=x ∨ z=y
  have ax : A x := .inl rfl
  have ay : A y := .inr rfl
  have low (all : ∀ z, Growth.Step K A z → Range.Precedes K z e) :
      Range.Precedes K x y :=
    Range.chain r ((Range.transport r (r.1.1 o)).mp all x ax)
      ((Range.least r).mpr r.spine.origin y)
  obtain ⟨d,row,top⟩ := step
  rcases row with old|⟨u,v,su,sv,kv⟩
  · exact (Range.escape r old top).elim
  rcases su with rfl|rfl <;> rcases sv with rfl|rfl
  · exact .inr ((Range.transport r kv).mp top _ ay)
  · exact .inl (low (datum_functional r.datum _ _ _ _ kv xy ▸ top))
  · exact .inl (low (adjoint_unique r.spine (Cycle.flip r xy kv) (adjoint_unit r.spine) ▸ top))
  exact .inl ((Range.transport r kv).mp top _ ax)

/-- It suffices to test perpendicular pairs already below the very
    first stage. Normalize any two squared radii by their sum. -/
theorem sd_batch_cover (r : ReturnsAt K e f o)
    (test : ∀ x y, Range.Hull K (Growth.Stage K 1) x → Range.Hull K (Growth.Stage K 1) y →
      K x y e → ∃ d, Growth.Step K (fun z => z=x ∨ z=y) d ∧
        ∀ z, Growth.Step K (fun z => z=x ∨ z=y) z → Range.Precedes K z d) :
    UnitCoverage (Links K) := by
  obtain ⟨p,anc,ab,_⟩ := geometry r
  have op := Seed.moves p.incidence p.moves
  have cent : NormsCentral (Links K) e f := unit_central ab
  apply (unit_coverage_iff p anc ab).mpr
  intro a b sa sb
  have ra := (norm_square_fixed p sa).1
  have rb := (norm_square_fixed p sb).1
  rcases p.split ra with zero|na
  · exact .inl ⟨b,sb,op.commute p.origin (op.plus_zero rb zero)⟩
  obtain ⟨h,sum⟩ := op.sum_exists p.origin ra rb
  have sh := square_sum p anc sa sb sum
  have nh := norm_sum_live p sa sb na sum
  obtain ⟨k,rk,nk,hk,kh,_⟩ := p.two_sided_inverse sum.1 nh
  have sk := square_inverse p cent sh hk
  obtain ⟨u,ka⟩ := p.product rk ra
  obtain ⟨v,kb⟩ := p.product rk rb
  have su := square_product p cent sk sa ka
  have sv := square_product p cent sk sb kb
  have uv := p.left_dist sum ka kb kh
  obtain ⟨x,xx,_⟩ := perpendicular_square p anc e su
  obtain ⟨y,yy,xy⟩ := perpendicular_square p anc x sv
  have hx := (joint_hull_radius r xx).mpr ⟨v,sv,uv⟩
  have hy := (joint_hull_radius r yy).mpr ⟨u,su,op.commute p.origin uv⟩
  have unit := Range.copy_entry r (r.1.1 o) (origin_pair p o) xy
  rcases sd_batch_pair r unit (test x y hx hy unit) with le|ge
  · exact .inl ((norm_mul_iff p cent sk nk ka kb).mp ((Range.radius_iff r xx yy).mp le))
  exact .inr ((norm_mul_iff p cent sk nk kb ka).mp ((Range.radius_iff r yy xx).mp ge))

/-- Total coverage is exactly the extension of stage maxima to all
    nonempty finite samples in the first closed ball. -/
theorem sd_batch_iff (r : ReturnsAt K e f o) :
    UnitCoverage (Links K) ↔ ∀ S, Batch S → (∃ x, S x) →
      (∀ x, S x → Range.Hull K (Growth.Stage K 1) x) →
        ∃ d, Growth.Step K S d ∧ ∀ z, Growth.Step K S z → Range.Precedes K z d := by
  constructor
  · intro cov S fs live _
    obtain ⟨m,d,sm,row,_,top,_⟩ := sd_batch_extend r cov fs live
    exact ⟨d,.inr ⟨m,m,sm,sm,row⟩,top⟩
  intro test
  apply sd_batch_cover r
  intro x y hx hy _
  refine test _ (Release.insert y (Release.single x)) ⟨x,.inl rfl⟩ ?_
  rintro z (rfl|rfl)
  · exact hx
  exact hy

/-- Central growth and this local form of finite attainment jointly
    produce the full linked history on the returned table. -/
theorem sd_batch_history (r : ReturnsAt K e f o) :
    script_sign_history K ↔ (∃ x, ordered_grows K x) ∧
      ∀ S, Batch S → (∃ x, S x) → (∀ x, S x → Range.Hull K (Growth.Stage K 1) x) →
        ∃ d, Growth.Step K S d ∧ ∀ z, Growth.Step K S z → Range.Precedes K z d :=
  (script_sign_basis r).trans (and_congr Iff.rfl (sd_batch_iff r))

/-- The same finite condition can be read inside any one radially
    closed fixed state. Its witnesses still work in every state. -/
theorem sd_batch_fixed (r : ReturnsAt K e f o) (fix : Range.Fixed K S) :
    UnitCoverage (Links K) ↔ ∀ T, Batch T → (∃ x, T x) → (∀ x, T x → S x) →
      ∃ m d, T m ∧ K m m d ∧ S d ∧ ¬ T d ∧
        (∀ z, Growth.Step K T z → Range.Precedes K z d) ∧
        (∀ x, T x → History.Visible K e f d x) ∧
        ∀ L, FullReply K L → Agree K L ∧ L m m d := by
  constructor
  · intro cov T fs live sub
    obtain ⟨m,d,tm,row,fresh,top,vis,agree⟩ := sd_batch_extend r cov fs live
    have old := sub m tm
    exact ⟨m,d,tm,row,((Range.fixed_iff r).mp fix).2.2 _ _ _ old old row,fresh,top,vis,agree⟩
  intro get
  apply (sd_batch_iff r).mpr
  intro T fs live early
  obtain ⟨m,d,tm,row,_,_,top,_⟩ := get T fs live (fun x h => Range.contains r fix 1 x (early x h))
  exact ⟨d,.inr ⟨m,m,tm,tm,row⟩,top⟩

#print axioms sd_batch_fixed
#print axioms sd_batch_max
#print axioms sd_batch_extend
#print axioms sd_batch_pair
#print axioms sd_batch_cover
#print axioms sd_batch_iff
#print axioms sd_batch_history
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
