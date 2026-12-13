import NativeDirectionArithmetic
import NativeDirectionRadius
import NativeDirectionSigns
import NativeDirectionSelect

/-! Start with just the incidence relation and marks. Both measurement
tables are outputs. Each alone recovers counting, the scalar operations,
the other reading, and both signed tables. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction
open Seed
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l m : X}

open Projective (quadrance spread metric)
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

structure FromReading (Q : X → X → Prop) (e : X) (A : X → X → X → Prop) : Prop where
  table : Observed A
  decoded : Reading Q e A
  operations : Computation A
  signs : SignComparison (Flow.Signed A true) (Flow.Signed A false)
  radius : ∀ o, Origin Q o → ∀ x y, Basis.Matches A o x y ↔
    ∃ S, TableAction (Flow.Signed A true) S ∧ TableAction (Flow.Signed A false) S ∧ S x y

structure Geometry (Q : X → X → Prop) (e f : X) : Prop where
  bootstrap : Basis.Bootstrap Q e f
  quadrance_only : FromReading Q e (quadrance Q e true)
  spread_only : FromReading Q e (spread Q e true)
  agree : ∀ x y q t, Flow.Rebuild (quadrance Q e true) x y q t ↔
    Flow.Rebuild (spread Q e true) x y q t
  equal : ∀ o, Origin Q o → ∀ x q s, metric Q e true o x q s → (q=s ↔ Normalized Q x)
  half : ∀ o, Origin Q o → ∃ h t, metric Q e true o e h h ∧
    Projective.plus Q e h h e ∧ Projective.plus Q e e e t ∧
    Projective.inverse Q e t h ∧ Projective.inverse Q e h t ∧
    ∀ x, Projective.plus Q e x x e ↔ x=h
  signs : SignComparison (Dual Q e true) (Dual Q e false)

theorem Mobile.recover (m : Mobile Q e f i) (a : Flow.Channel Q e A) : FromReading Q e A := by
  have obs : Observed A := observed_iff.mpr ⟨_,_,_,_,m,a⟩
  have r := m.read a
  exact ⟨obs,r,obs.compute,obs.signs,fun _ ho => joint_radius m.panel (mobile_iff.mp m).2
    ho a true (r.arithmetic.signed true) false (r.arithmetic.signed false)⟩

theorem PlaneData.recover (d : PlaneData Q e f) : Geometry Q e f := by
  obtain ⟨_,m⟩ := plane_iff.mp d
  have a := Basis.quad Q e
  have b := Basis.spr Q e
  refine ⟨m.bootstrap,m.recover a,m.recover b,(paired m a b).1,
    fun _ ho _ _ _ g => midpoint_iff m ho g,?_,d.signs⟩
  intro o ho
  obtain ⟨h,t,g,s,add,inv,rev⟩ := half m ho
  exact ⟨h,t,g,s,add,inv,rev,half_unique m.panel add inv⟩

theorem geometry_iff (p : ReciprocalPanel Q e f i) : Sweep Q e ↔ Geometry Q e f :=
  ⟨fun h => (mobile_iff.mpr ⟨geometric_iff.mpr p,(sweep_iff p).mp h⟩).plane.recover,
    fun g => (bootstrap p).mpr g.bootstrap⟩

theorem Raw.recover (k : Raw K) :
    ∃ e f b, let Q := TableEdges K
      Geometry Q e f ∧ Agree K (Recompute K) ∧ (Pole K ↔ b=false) ∧
      Agree K (Flow.Signed (quadrance Q e true) b) ∧
      Agree K (Flow.Signed (spread Q e true) b) ∧
      ∀ x y, Movable K x y ↔ Diagonal K x y := by
  obtain ⟨e,f,b,d,_,fixed,tag,_,orbits,_,all⟩ := k.solution
  exact ⟨e,f,b,d.recover,fixed,tag,(all _ (Basis.quad _ _)).2.2.1,
    (all _ (Basis.spr _ _)).2.2.1,orbits⟩

#print axioms Mobile.recover
#print axioms PlaneData.recover
#print axioms geometry_iff
#print axioms Raw.recover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction
