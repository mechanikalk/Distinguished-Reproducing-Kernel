import ReturnKeepRows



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


variable {L A B : X → X → X → Prop}


/-- If the trial unit had no contact, every point would have empty
    incidence. Saturation would then make any constant output index
    another constant row, contradicting the old empty origin. -/
theorem kp_awake (w : Trial K e f o) (v : Transport L (Variation K e f))
    (eq : Equivalent (Links K) (Links L)) (row : ConstantRow L c a) :
    ¬ Origin (Links K) e := by
  intro z
  have empty (x : X) : Origin (Links K) x := by
    have r : Radial (Links K) e x := .inr (fun ⟨i,h,_⟩ => z i h)
    rcases w.2.2.1.1 x ⟨x,r,fun _ => Iff.rfl⟩ with h|⟨_,_,pair,ex⟩
    · exact h.symm ▸ w.2.1
    exact (pair.zero ex).mp z
  have same (k : X) : Same (Links K) k c a :=
    fun t _ => ⟨fun h => (empty c t h).elim,fun h => (empty a t h).elim⟩
  have ca : Variation K e f c a := .inr ⟨same e,same f⟩
  have aa : ConstantRow L a a := fun y => (v.2.2 ca (variation_self _ _ _ y) a).mp (row y)
  exact empty c a ((eq c a).mpr (.inl ⟨a,a,row a,aa⟩))

theorem kp_restore (w : Trial K e f o)
    (eq : Equivalent (Links K) (Links (SaturatedRead K e f (JointRead K e f o))))
    (old : ConstantRow (SaturatedRead K e f (JointRead K e f o)) c a) :
    Transport K (Variation K e f) ∧
    Agree (SaturatedRead K e f (JointRead K e f o)) (JointRead K e f o) := by
  have v := kp_variation K e f o
  have d := kp_bridge v eq
  have rows := kp_rows w (kp_awake w v eq old)
  have linkrows {x y : X} (h : Variation K e f x y) : SameRow (Links K) x y :=
    fun t => d.edge h (variation_self K e f t)
  have tr : Transport K (Variation K e f) :=
    ⟨d.left,d.right,fun a b => rows.2.2 (linkrows a) (linkrows b)⟩
  exact ⟨tr,saturated_restore tr (fun _ _ _ _ => joint_read_rows e f o)⟩

/-- An arbitrary constant row in the output supplies addresses
    for the entire carrier. Neither its index nor its label is fixed. -/
theorem kp_free_expand (w : Trial K e f o)
    (eq : Equivalent (Links K) (Links (SaturatedRead K e f (JointRead K e f o))))
    (old : ConstantRow (SaturatedRead K e f (JointRead K e f o)) c a) :
    Expansion (Links K) (SaturatedRead K e f (JointRead K e f o)) e f o (JointStop K e f o) := by
  obtain ⟨tr,read⟩ := kp_restore w eq old
  have ne := kp_awake w (kp_variation K e f o) eq old
  obtain ⟨_,_,_,_,_,_,stop,_⟩ := (read c e a).mp (old e)
  have thin : Thin (Links K) := stop_thin (kp_rows w ne) stop
  have s : Productive K e f o := ⟨c,e,a,(read c e a).mp (old e)⟩
  obtain ⟨_,m,me⟩ := s.slides
  have site := w.site ne thin
    (fun _ _ a b t => (Transport.links tr).edge (.inr ⟨a,b⟩) (variation_self K e f t))
    m me (fun x => ((read c x a).mp (old x)).2.1)
  have p := site.spine m me ne
  exact expand_at site (fun x y h => (eq x y).mpr (.inl h)) ⟨c,e,a,old e⟩
    (fun x y z => (read x y z).trans (joint_evolve p w x y z))

/-- The retained unit row supplies the arbitrary row in the preceding theorem. -/
theorem kp_expand (w : Trial K e f o)
    (eq : Equivalent (Links K) (Links (SaturatedRead K e f (JointRead K e f o))))
    (old : ConstantRow (SaturatedRead K e f (JointRead K e f o)) o e) :
    Expansion (Links K) (SaturatedRead K e f (JointRead K e f o)) e f o (JointStop K e f o) :=
  kp_free_expand w eq old

#print axioms kp_awake
#print axioms kp_restore
#print axioms kp_free_expand
#print axioms kp_expand
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
