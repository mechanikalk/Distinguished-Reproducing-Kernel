import TransportFaces
import ReturnMacPair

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


/-- The cube of some row equals the sum of the unit with itself.
    No externally specified number or scalar operation occurs here. -/
def tx_root (Q : X → X → Prop) (e o : X) :=
  ∃ b r s, IntrinsicSum Q e e b ∧ am_mul Q e o r r s ∧ am_mul Q e o r s b

/-- The earlier product and the current row action agree on scalar inputs.
    The two presentations need only share their contact relation and marks
    for zero and one. Their second coordinate vectors may differ. -/
theorem tx_product (w : rw_marked Q e o f M D P) (p : Spine Q e g o)
    (rb : Radial Q e b) : am_mul Q e o a b c ↔ Times Q e g a b c := by
  have send : ∀ {v : X}, am_mul Q e o a b v → Times Q e g a b v := by
    rintro v (⟨ao,vo⟩|⟨H,J,h,ea,bv⟩)
    · have za := p.pin ((am_is_zero w).mpr ao)
      have zv := p.pin ((am_is_zero w).mpr vo)
      exact za.symm ▸ zv.symm ▸ p.times_zero_left rb
    exact sc_product p (am_exact w h) ea rb bv
  refine ⟨send,?_⟩
  intro m
  obtain ⟨v,h,_⟩ := am_total w (rw_align (product_axes m).1) b
  exact p.incidence.rays.single (send h) m ▸ h

theorem tx_double (w : rw_marked Q e o f M D P) (p : Spine Q e g o) :
    Plus Q e g e e b ↔ IntrinsicSum Q e e b := by
  have pair := p.incidence.projective_plus p.moves e e b
  refine ⟨fun h => (pair.mpr h).2.2.2,?_⟩
  intro h
  exact pair.mp ⟨.inl rfl,.inl rfl,(p.aligned_axis b).mp (an_sum_axis w am_unit am_unit h),h⟩

theorem tx_cube (w : rw_marked Q e o f M D P) (p : Spine Q e g o) :
    cb_cube Q e g ↔ tx_root Q e o := by
  constructor
  · rintro ⟨r,s,b,rr,sr,ee⟩
    have rr' := (tx_product w p (product_axes rr).2).mpr rr
    have sr' := (tx_product w p (product_axes sr).2).mpr sr
    exact ⟨b,r,s,(tx_double w p).mp ee,rr',ah_reverse w (ad_axis w rr') sr'⟩
  rintro ⟨b,r,s,ee,rr,rs⟩
  have ar := ad_axis w rr
  have rr' := (p.aligned_axis r).mp ar
  have sr := ah_reverse w (am_closed w rr ar) rs
  exact ⟨r,s,b,(tx_product w p rr').mp rr,(tx_product w p rr').mp sr,(tx_double w p).mpr ee⟩

theorem tx_target (w : rw_marked (Links K) e o f M D P) (r : ReturnsAt K e g o) :
    cb_target K e ↔ tx_root (Links K) e o :=
  (cb_image_of r (fun _ _ => Iff.rfl) r.spine).trans (tx_cube w r.spine)

theorem tx_present (r : ReturnsAt K e g o) (sol : rf_solution (Links K) e K L) :
    ∃ f M D P, rw_marked (Links K) e o f M D P ∧
      (cb_target K e ↔ tx_root (Links K) e o) := by
  obtain ⟨⟨u,f,M,D,P,w⟩,_⟩ := rw_pointed.mp ⟨K,L,sol⟩
  have eq := r.spine.pin (ra_origin w)
  have v : rw_marked (Links K) e o f M D P := eq ▸ w
  exact ⟨f,M,D,P,v,tx_target v r⟩

/-- Both planes admit the same row reconstruction. One has no scalar
    whose cube is the doubled unit, while the other does. -/
theorem tx_pair :
    ∃ (X Y : Type) (Q : X → X → Prop) (N : Y → Y → Prop)
      (e o f : X) (M D P : X → X → Prop) (i j k : Y) (U V W : Y → Y → Prop),
      rw_marked Q e o f M D P ∧ rw_marked N i j k U V W ∧
      ¬ tx_root Q e o ∧ tx_root N i j := by
  obtain ⟨X,K,L,e,g,o,_,h,miss,_⟩ := mc_first
  obtain ⟨Y,C,A,i,l,j,_,p,hit,_⟩ := mc_second
  obtain ⟨f,M,D,P,v,b⟩ := tx_present h.1 h.2.2.2.1
  obtain ⟨k,U,V,W,w,c⟩ := tx_present p.1 p.2.2.2.1
  exact ⟨X,Y,Links K,Links C,e,o,f,M,D,P,i,j,k,U,V,W,v,w,fun t => miss (b.mpr t),c.mp hit⟩


#print axioms tx_root
#print axioms tx_product
#print axioms tx_double
#print axioms tx_cube
#print axioms tx_target
#print axioms tx_present
#print axioms tx_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
