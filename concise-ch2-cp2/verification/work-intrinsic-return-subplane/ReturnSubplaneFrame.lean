import ReturnSubplaneBase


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

/-- On the actual names of a solution, either table reads the compact
    quadrance and spread of the incidence recovered from the first table. -/
theorem gp_frame_native (h : rf_solution Q e K L) :
    Agree (ReadQ K) (Projective.quadrance (Links K) e true) ∧
    Agree (ReadS K) (Projective.spread (Links K) e true) ∧
    Agree (ReadQ L) (Projective.quadrance (Links K) e true) ∧
    Agree (ReadS L) (Projective.spread (Links K) e true) := by
  obtain ⟨a,_,_,_,ql,sl⟩ := rf_again h
  obtain ⟨_,_,eq,_⟩ := (rf_selection (rf_exist.mpr ⟨e,K,L,a⟩)).mp a
  have obs := ev_solution_iff.mp (rf_solution_iff.mp h)
  obtain ⟨_,_,_,r,_⟩ := po_sound obs
  have core := po_move_return r (po_outputs obs).1
  obtain ⟨d,c⟩ := ex_reconstruct (gr_exact.mp core)
  obtain ⟨q,s⟩ := ir_readings d c
  obtain ⟨u,v⟩ := sh_metric_along eq (fun _ _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl)
  have qr : Agree (ReadQ K) (Projective.quadrance (Links K) e true) :=
    fun x y z => (u x y z).trans (q x y z)
  have sr : Agree (ReadS K) (Projective.spread (Links K) e true) :=
    fun x y z => (v x y z).trans (s x y z)
  exact ⟨qr,sr,fun x y z => (ql x y z).trans (qr x y z),
    fun x y z => (sl x y z).trans (sr x y z)⟩

/-- The very bridge in the frame carries the two actual tables, arithmetic
    and both signs of both projective measurements. -/
theorem gp_frame (h : rf_solution Q e K L) (u : cx_frame K e R E F O) :
    ∃ G, Bridge (Links K) R G ∧ G e E ∧ ir_carry G K (Dual R E true) ∧
      ir_carry G L (Dual R E false) ∧ ir_carry_ops G (Links K) R e E ∧
      ∀ sign, ir_carry G (Projective.quadrance (Links K) e sign) (Projective.quadrance R E sign) ∧
        ir_carry G (Projective.spread (Links K) e sign) (Projective.spread R E sign) := by
  obtain ⟨law,st,G,d,ee⟩ := u
  have eq := (sx_dual st).2.1
  have b : Bridge (Links K) (Links (Dual R E true)) G :=
    ⟨d.left,d.right,fun i j => (d.edge i j).trans (eq _ _)⟩
  have pair := tn_across_compact h (tn_direct law) b
  have p : DistinctAxis (Links K) e := (rf_again h).1.1
  have q : DistinctAxis R E := st.1.axis
  exact ⟨G,d,ee,pair.1.mpr ee,pair.2.mpr ee,ir_carry_operations p q d ee,
    fun sign => ⟨ir_carry_quadrance p q d ee sign,ir_carry_spread p q d ee sign⟩⟩

/-- Include direct readings of the original compact table on that same
    bridge, even in a presentation with repeated names for rows. -/
theorem gp_frame_readings (h : rf_solution Q e K L) (u : cx_frame K e R E F O) :
    ∃ G, Bridge (Links K) R G ∧ G e E ∧ ir_carry G K (Dual R E true) ∧
      ir_carry G L (Dual R E false) ∧ ir_carry_ops G (Links K) R e E ∧
      (∀ sign, ir_carry G (Projective.quadrance (Links K) e sign) (Projective.quadrance R E sign) ∧
        ir_carry G (Projective.spread (Links K) e sign) (Projective.spread R E sign)) ∧
      ir_carry G (ReadQ K) (Projective.quadrance R E true) ∧
      ir_carry G (ReadS K) (Projective.spread R E true) := by
  obtain ⟨G,d,ee,k,l,ops,meas⟩ := gp_frame h u
  obtain ⟨q,s,_⟩ := gp_frame_native h
  exact ⟨G,d,ee,k,l,ops,meas,fun i j k => (q _ _ _).trans ((meas true).1 i j k),
    fun i j k => (s _ _ _).trans ((meas true).2 i j k)⟩

#print axioms gp_frame_native
#print axioms gp_frame
#print axioms gp_frame_readings
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
