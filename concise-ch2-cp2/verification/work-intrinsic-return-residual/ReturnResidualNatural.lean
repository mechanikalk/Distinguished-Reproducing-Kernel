import ReturnResidualFaithful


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

/-- The order of a motion and a turn is invisible to all rows. -/
def rs_natural (Q D M : X → X → Prop) :=
  ∀ {x y u v t}, D x u → M x y → D y t → M u v → SameRow Q t v

theorem rs_observe (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (ne : ¬ Origin Q e) (loc : ct_axis Q e o) (rot : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (d : Bridge Q Q D) (m : sc_pair Q M N) (c : rs_edge Q M N D) :
    rs_natural Q D M := by
  obtain ⟨j,u,v,w,ju,⟨y,jy,yv⟩,⟨l,ul,lw⟩,vw⟩ := c
  obtain ⟨z,zw⟩ := d.right w
  have p := ir_pair d.flip m
  obtain ⟨k,jk⟩ := p.1.1 j
  have uz : ir_push (Reverse D) N u z := ⟨l,w,ul,zw,lw⟩
  have eq := ge_touch (ge_same_direction m p jy jk)
    ((d.edge yv zw).mpr vw) ((p.2.2 jk uz).mp ju)
  intro x a b c t xb xa at' bc
  obtain ⟨h,hc⟩ := d.right c
  exact (ir_push_row d at' hc).mp (rs_faithful sym zero ne loc rot m p
    (fun silent => silent _ ju) jy jk eq xa ⟨b,c,xb,hc,bc⟩)

theorem rs_compose {P T : X → X → Prop} (d : Bridge Q Q D)
    (p : sc_pair Q P T) (a : rs_natural Q D M) (b : rs_natural Q D P) :
    rs_natural Q D (Chain M P) := by
  rintro x y u v t xu ⟨i,xi,iy⟩ yt ⟨k,uk,kv⟩
  obtain ⟨j,ij⟩ := d.left i
  obtain ⟨l,jl⟩ := p.1.1 j
  have r := b ij iy yt jl
  have s := (ge_rows p jl kv).mp (a xu xi ij uk)
  exact fun w => (r w).trans (s w)

theorem rs_transfer {P T : X → X → Prop} (d : Bridge Q Q D)
    (p : sc_pair Q P T) (h : ∀ {x y z}, M x y → P x z → SameRow Q y z)
    (r : rs_natural Q D P) : rs_natural Q D M := by
  intro x y u v t xu xy yt uv
  obtain ⟨a,xa⟩ := p.1.1 x
  obtain ⟨b,ub⟩ := p.1.1 u
  obtain ⟨k,ak⟩ := d.left a
  have s := (ir_push_row d yt ak).mp (h xy xa)
  exact fun w => (s w).trans (((r xu xa ak ub) w).trans ((h uv ub w).symm))

/-- For the outward leg followed by the return along its partner,
    the inverse is itself the incidence partner. -/
theorem rs_positive (sym : ∀ x y, Q x y → Q y x) (m : sc_pair Q M N) :
    sc_pair Q (Chain M (Reverse N)) (Reverse (Chain M (Reverse N))) := by
  have p := sc_join m (ro_inverse (sc_swap sym m))
  refine ⟨p.1,(ro_inverse p).1,?_⟩
  rintro x y u v xu ⟨z,vz,yz⟩
  exact p.2.2 xu ⟨z,yz,vz⟩

#print axioms rs_natural
#print axioms rs_observe
#print axioms rs_compose
#print axioms rs_transfer
#print axioms rs_positive
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
