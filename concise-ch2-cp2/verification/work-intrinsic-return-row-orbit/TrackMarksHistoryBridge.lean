import TrackMarks
import ReturnArithmeticBridge
import ReturnEntryPairing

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

variable {p q r s n g : X}

/-- Moving the second argument in a row comparison agrees with moving
    the first argument in the earlier reversed entry test. -/
theorem tmh_value (w : rw_marked (Links K) e o f M D P)
    (s : rf_solution (Links K) e K L) :
    Projective.pairing (Links K) e x y z ↔ ap_value (Links K) e o x y z := by
  obtain ⟨_,_,_,_,_,_,_,_,_,proc,eq,_⟩ := oc_again s
  have base := cf_move_base eq proc.1
  exact (ent_pairing base).symm.trans (ab_value w s.1).symm

theorem tmh_times (w : rw_marked Q e o f M D P) (p : Spine Q e g o)
    (h : Projective.times Q e x y z) : am_mul Q e o x y z := by
  have m := (p.incidence.projective_times p.moves _ _ _).mp h
  exact (tx_product w p (product_axes m).2).mpr m

theorem tmh_cube (w : rw_marked Q e o f M D P) (p : Spine Q e g o)
    (h : Cube Q e x y) : cq_cube Q e o x y := by
  obtain ⟨s,xx,sx⟩ := h
  have m := tmh_times w p xx
  exact ⟨s,m,ah_reverse w (ad_axis w m) (tmh_times w p sx)⟩

theorem tmh_compact (w : rw_marked (Links K) e o f M D P)
    (p : Spine (Links K) e g o) (s : rf_solution (Links K) e K L)
    (h : Dual (Links K) e true x y z) : ac_compact (Links K) e o x y z := by
  obtain ⟨a,⟨t,read,add⟩,cube⟩ := h
  obtain ⟨u,aa,au⟩ := tmh_cube w p cube
  exact ⟨t,(tmh_value w s).mp read,a,u,add.2.2.2,aa,au⟩

theorem tmh_other (w : rw_marked (Links K) e o f M D P)
    (p : Spine (Links K) e g o) (s : rf_solution (Links K) e K L)
    (h : Dual (Links K) e false x y z) : ac_partner (Links K) e o x y z := by
  obtain ⟨a,⟨t,read,sub⟩,out⟩ := h
  change ∃ d, Cube (Links K) e a d ∧ ((Origin (Links K) d ∧ Origin (Links K) z) ∨
    Projective.inverse (Links K) e d z) at out
  obtain ⟨d,cube,inv⟩ := out
  obtain ⟨n,tn,_⟩ := (an_group w).inverse t
  obtain ⟨u,aa,au⟩ := tmh_cube w p cube
  have ta : IntrinsicSum (Links K) t a e := sub.2.2.2
  refine ⟨t,n,d,(tmh_value w s).mp read,tn,⟨a,u,ro_back w (an_swap w ta) tn,aa,au⟩,?_⟩
  exact inv.imp (fun z => ⟨(am_is_zero w).mp z.1,(am_is_zero w).mp z.2⟩)
    (fun hz => tmh_times w p hz)

/-- The same two tables used by the history satisfy the row reading rule
    on the actual contact names, including the reciprocal at its pole. -/
theorem tmh_readings (w : rw_marked (Links K) e o f M D P)
    (r : ReturnsAt K e g o) (s : rf_solution (Links K) e K L) :
    Concise.ContactInput.readings (Links K) e K L := by
  have sep : DistinctAxis (Links K) e := s.1
  obtain ⟨p,anc,ab,k⟩ := geometry r
  have l := (sgl_equation.mp s).2.2
  apply (tl_formula w).mpr
  constructor
  · intro x y z
    apply Iff.trans (k x y z)
    refine ⟨tmh_compact w p s,?_⟩
    intro val
    obtain ⟨u,ru,t,_⟩ := Polar.dual_value p anc ab true x y
    have zu := sep ru (ac_compact_unique w val (tmh_compact w p s t))
    exact zu.symm ▸ t
  intro x y z
  apply Iff.trans (l x y z)
  refine ⟨tmh_other w p s,?_⟩
  intro val
  obtain ⟨u,ru,t,_⟩ := Polar.dual_value p anc ab false x y
  have zu := sep ru (ac_partner_unique w val (tmh_other w p s t))
  exact zu.symm ▸ t

#print axioms tmh_value
#print axioms tmh_times
#print axioms tmh_cube
#print axioms tmh_compact
#print axioms tmh_other
#print axioms tmh_readings
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
