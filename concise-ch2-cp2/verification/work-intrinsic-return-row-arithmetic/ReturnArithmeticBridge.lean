import ReturnArithmeticField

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

variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
variable {L : X → X → X → Prop}

/-! Comparison with literal representatives.  Separation is used only here,
after row arithmetic has already been constructed. -/

theorem ab_zero (w : rw_marked Q e o f M D P) (d : DistinctAxis Q e) :
    SameRow Q a o ↔ a=o :=
  ⟨d (zero_axis (ra_origin w)),fun eq => eq.symm ▸ (am_refl : SameRow Q o o)⟩

theorem ab_mul (w : rw_marked Q e o f M D P) (d : DistinctAxis Q e) :
    am_mul Q e o a b c ↔ ls_mul Q e o a b c :=
  or_congr (and_congr (ab_zero w d) (ab_zero w d)) Iff.rfl

theorem ab_star (w : rw_marked Q e o f M D P) (d : DistinctAxis Q e) :
    am_star Q e o a b ↔ ls_star Q e o a b :=
  or_congr (and_congr (ab_zero w d) (ab_zero w d)) Iff.rfl

theorem ab_add (w : rw_marked Q e o f M D P) (d : DistinctAxis Q e)
    (ra : Radial Q e a) (rb : Radial Q e b) :
    IntrinsicSum Q a b c ↔ ls_add Q e o M a b c := by
  have l := rw_restore w d
  constructor
  · intro s
    have rc := rw_exact d (an_sum_axis w (rw_align ra) (rw_align rb) s)
    exact (ls_add_intrinsic l ra rb rc).mpr s
  intro t
  exact (ls_add_intrinsic l ra rb (ls_add_radial l rb t)).mp t

theorem ab_sub (w : rw_marked Q e o f M D P) (d : DistinctAxis Q e)
    (ra : Radial Q e a) (rb : Radial Q e b) :
    IntrinsicSum Q c b a ↔ ls_sub Q e o M a b c := by
  obtain ⟨z,rz,diff,back,pin,_⟩ := ls_difference (rw_restore w d) ra rb
  have sum := (ab_add w d rz rb).mpr back
  constructor
  · intro s
    have eq := d rz ((an_group w).cancel (an_swap w s) (an_swap w sum) am_refl)
    exact eq.symm ▸ diff
  intro t
  exact (pin c t).symm ▸ sum

/-- The earlier entry convention moves the first argument.  The row
comparison moves the second, hence the reversal of the two inputs. -/
theorem ab_value (w : rw_marked Q e o f M D P) (d : DistinctAxis Q e) :
    ap_value Q e o x y a ↔ ent_kernel Q e y x a := by
  have send {u} (v : ap_value Q e o x y u) : ent_kernel Q e y x u := by
    refine ⟨rw_exact d v.1,?_⟩
    intro H J p
    constructor
    · rintro ⟨b,yb,bx⟩
      obtain ⟨t,et⟩ := p.1.1 e
      exact ⟨t,et,w.1 _ _ ((v.2 (.inr ⟨H,J,p,et,yb⟩)).mp (w.1 _ _ bx))⟩
    rintro ⟨t,et,tu⟩
    obtain ⟨b,yb⟩ := p.1.1 y
    exact ⟨b,yb,w.1 _ _ ((v.2 (.inr ⟨H,J,p,et,yb⟩)).mpr (w.1 _ _ tu))⟩
  refine ⟨send,?_⟩
  intro k
  obtain ⟨u,v,_⟩ := ap_total w x y
  exact (ent_unique (ls_base (rw_restore w d)) (send v) k) ▸ v


/-- A single chart reads both row operations at every radial triple. -/
theorem ab_chart (w : rw_marked Q e o f M D P) (d : DistinctAxis Q e) :
    ∃ (A : X → X → Prop) (Y : Type) (R : Y → Y → Prop) (F : X → Y → Prop) (E I O : Y),
      sc_pair Q A A ∧ Bridge (ProbeHit Q A) R F ∧ F e E ∧ F o O ∧
      Spine R E I O ∧ Anchor R E ∧
      ∀ a b z a' b' z', Radial Q e a → Radial Q e b → Radial Q e z →
        F a a' → F b b' → F z z' →
        (am_mul Q e o a b z ↔ Times R E I a' b' z') ∧
        (IntrinsicSum Q a b z ↔ Plus R E I a' b' z') := by
  obtain ⟨A,Y,R,F,E,I,O,p,g,fe,fo,s,h,read⟩ := ls_chart (rw_restore w d)
  refine ⟨A,Y,R,F,E,I,O,p,g,fe,fo,s,h,?_⟩
  intro a b z a' b' z' ra rb rz fa fb fz
  obtain ⟨mul,add⟩ := read a b z a' b' z' ra rb rz fa fb fz
  exact ⟨(ab_mul w d).trans mul,(ab_add w d ra rb).trans add⟩

#print axioms ab_zero
#print axioms ab_mul
#print axioms ab_star
#print axioms ab_add
#print axioms ab_sub
#print axioms ab_value
#print axioms ab_chart
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
