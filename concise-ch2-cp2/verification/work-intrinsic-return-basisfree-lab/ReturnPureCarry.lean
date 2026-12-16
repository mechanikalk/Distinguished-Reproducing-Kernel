import ReturnCorDual
import ReturnPureActionPartner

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

variable {W : X → Y → Prop} {x' y' z' : Y}

/-- A radial output on the grid is compared by the axis relation itself. -/
theorem pure_carry_axis (s : Start Q e f o) (r : rf_law Q e o)
    (t : Start R E F O) (v : rf_law R E O) (w : cor_plane_axes Q e f o R E F O W)
    (g : gp_grid Q e f R E F W x x') (rx : Radial Q e x) : W x x' := by
  have p := s.1.spine
  have q := t.1.spine
  obtain ⟨a,b,c,d,u,g,i,j⟩ := g
  obtain ⟨a₀,b₀⟩ := p.incidence.coords p.moves u (p.incidence.axis p.origin rx) (fun _ => Iff.rfl)
  subst a b
  have d₀ := cor_axes_single r s v t w j (cor_axes_marks r s v t w).2
  subst d
  have eq := t.1.axis g.1 (q.labels g (q.incidence.axis q.origin g.1))
  exact eq.symm ▸ i

/-- An axis closed under addition and negation contains the difference
    of the unit and the pairing. -/
theorem pure_carry_difference (s : Start Q e f o) (ca : idc_core Q e f o a)
    (diff : Plus Q e f a b e) : idc_core Q e f o b := by
  have p := s.1.spine
  have op := Seed.moves p.incidence p.moves
  have c := idc_closed Q e f o
  have ra := ((p.incidence.projective_plus p.moves _ _ _).mpr diff).1
  obtain ⟨j,neg⟩ := op.solve p.origin ra (zero_axis p.origin)
  have rj := ((p.incidence.projective_plus p.moves _ _ _).mpr neg).2.1
  obtain ⟨i,sum⟩ := op.sum_exists p.origin (.inl rfl) rj
  have one := op.plus_zero (show Radial Q e e from .inl rfl) p.origin
  have back := p.plus_medial (op.commute p.origin (op.plus_zero ra p.origin)) sum
    (op.commute p.origin one) neg one
  exact op.cancel p.origin back diff ▸ c.2.1 c.1 (c.2.2.1 ca neg) sum

/-- Evaluate both readings on the same paired inputs. All intermediate
    scalars stay inside the generated axis. -/
theorem pure_carry_step (s : Start Q e f o) (r : rf_law Q e o)
    (t : Start R E F O) (v : rf_law R E O) (w : cor_plane_axes Q e f o R E F O W)
    (i : gp_grid Q e f R E F W x x') (j : gp_grid Q e f R E F W y y')
    (k : gp_grid Q e f R E F W z z') :
    (rf_value Q (Deflect Q e) e x y z → rf_value R (Deflect R E) E x' y' z') ∧
    (rf_partner Q (Deflect Q e) e x y z → rf_partner R (Deflect R E) E x' y' z') := by
  obtain ⟨d,d',dd,xy,xy'⟩ := cor_axes_values r s t w i j
  obtain ⟨ee,oo⟩ := cor_axes_marks r s v t w
  have cl := idc_closed Q e f o
  have cd := (w.1.1 dd).1.1
  have mul {a b c : X} {u l : Y} (au : W a u) (bl : W b l) (prod : Times Q e f a b c) :
      ∃ m, W c m ∧ Times R E F u l m := by
    obtain ⟨m,cm⟩ := w.1.2.1 c ⟨cl.2.2.2.1 (w.1.1 au).1.1 (w.1.1 bl).1.1 prod,product_axis prod⟩
    exact ⟨m,cm,(w.1.2.2.2.2 au bl cm).mp prod⟩
  constructor
  · intro h
    obtain ⟨u,a,b,pair,sum,aa,ab⟩ := (pure_act_formula s).mp h
    have eq := pair_unique s.1.spine pair xy
    subst u
    obtain ⟨_,aw⟩ := w.1.2.1 a ⟨cl.2.1 cl.1 cd sum,sum.1⟩
    obtain ⟨_,bw,aa'⟩ := mul aw aw aa
    have zz := pure_carry_axis s r t v w k (product_axis ab)
    intro k' i' j' mi mj
    exact (pure_act_formula t).mpr ⟨_,_,_,xy',(w.1.2.2.2.1 ee dd aw).mp sum,aa',
      (w.1.2.2.2.2 aw bw zz).mp ab⟩ mi mj
  intro h
  obtain ⟨u,a,b,c,pair,diff,aa,ab,inv⟩ := (pure_act_partner_formula s).mp h
  have eq := pair_unique s.1.spine pair xy
  subst u
  obtain ⟨_,aw⟩ := w.1.2.1 a ⟨pure_carry_difference s cd diff,(product_axes aa).1⟩
  obtain ⟨_,bw,aa'⟩ := mul aw aw aa
  obtain ⟨_,cw,ab'⟩ := mul aw bw ab
  refine (pure_act_partner_formula t).mpr ⟨_,_,_,_,xy',(w.1.2.2.2.1 dd aw ee).mp diff,aa',ab',?_⟩
  rcases inv with null | inv
  · have zz := pure_carry_axis s r t v w k (zero_axis null.2)
    have c₀ := s.1.spine.pin null.1
    have z₀ := s.1.spine.pin null.2
    subst c z
    exact .inl ⟨(cor_axes_single r s v t w cw oo).symm ▸ t.1.spine.origin,
      (cor_axes_single r s v t w zz oo).symm ▸ t.1.spine.origin⟩
  have zz := pure_carry_axis s r t v w k (product_axes inv).2
  exact .inr ((w.1.2.2.2.2 cw zz ee).mp inv)

/-- Each comparison of generated axes intertwines both exact readings
    on the induced point grid. -/
theorem pure_carry (s : Start Q e f o) (r : rf_law Q e o)
    (t : Start R E F O) (v : rf_law R E O) (w : cor_plane_axes Q e f o R E F O W) :
    ir_carry (gp_grid Q e f R E F W) (rf_value Q (Deflect Q e) e) (rf_value R (Deflect R E) E) ∧
    ir_carry (gp_grid Q e f R E F W) (rf_partner Q (Deflect Q e) e) (rf_partner R (Deflect R E) E) := by
  have back : cor_plane_axes R E F O Q e f o (Reverse W) :=
    ⟨cx_reverse w.1,fun a b => (w.2 a b).symm⟩
  have rev {x : X} {y : Y} (g : gp_grid Q e f R E F W x y) :
      gp_grid R E F Q e f (Reverse W) y x := by
    obtain ⟨a,b,c,d,i,j,aa,bb⟩ := g
    exact ⟨c,d,a,b,j,i,aa,bb⟩
  constructor
  · intro x y z u l m i j k
    exact ⟨(pure_carry_step s r t v w i j k).1,
      (pure_carry_step t v s r back (rev i) (rev j) (rev k)).1⟩
  intro x y z u l m i j k
  exact ⟨(pure_carry_step s r t v w i j k).2,
    (pure_carry_step t v s r back (rev i) (rev j) (rev k)).2⟩

#print axioms pure_carry_axis
#print axioms pure_carry_difference
#print axioms pure_carry_step
#print axioms pure_carry
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
