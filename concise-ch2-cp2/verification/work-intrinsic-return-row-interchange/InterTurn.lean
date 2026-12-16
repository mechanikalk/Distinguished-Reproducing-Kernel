import InterCore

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

theorem il_active (w : il_raw Q e o f M P) (ea : Aligned Q e a)
    (na : ¬ Origin Q a) : ∃ H J, sc_pair Q H J ∧ H e a := by
  apply (il_raw_axis w ea).resolve_left
  intro ao
  exact na fun k ak => il_origin w k ((ao k).mp ak)

theorem il_contact (w : il_raw Q e o f M P) :
    ∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ ∃ H J, sc_pair Q H J ∧ H e a := by
  intro x xe
  obtain ⟨a,V,v,xa,ea⟩ := il_raw_local w x xe
  exact ⟨a,V,v,xa,il_active w ea (fun za => (v.origin xa).mpr za e xe)⟩

/-- A contact at the reference turns its entire live direction onto the
    axis. Pull a paired motion back along that turn to reverse silence. -/
theorem il_reverse (w : il_raw Q e o f M P) (ny : ¬ Origin Q y)
    (ey : sx_quiet Q e y) : sx_quiet Q y e := by
  intro t rt et
  obtain ⟨a,V,v,ta,_,_,p,ea⟩ := il_contact w t (w.1 _ _ et)
  obtain ⟨b,yb⟩ := v.left y
  have ba := (ir_aligned v yb ta).mp (rw_align rt)
  have eb := total_aligned_flip ((p.1.2.2 ea b).mpr ba)
  obtain ⟨_,_,r,eb'⟩ := il_active w eb (fun zb => ny ((v.origin yb).mpr zb))
  have h := ir_pair v.flip (sc_join (rb_shift_back r) p)
  exact oc_quiet w.1 h (x:=y) (y:=t) ⟨b,a,yb,ta,e,eb',ea⟩ ey e (.inl rfl) (w.1 _ _ et)

/-- The shift predecessor of f cannot miss the transverse direction.
    Otherwise the shift sends that silence to the two axes together,
    which characterizes the blank row. -/
theorem il_predecessor (w : il_raw Q e o f M P) (xf : M x f) : ¬ sx_quiet Q f x := by
  have z := il_origin w
  have q := w.2.2.2.1
  have nf := w.2.2.2.2.1
  intro fx
  have same : Same Q f x o := fun t r =>
    ⟨fun h => (fx t r h).elim,fun h => (z t h).elim⟩
  have fe := w.2.1.2.2 nf xf w.2.2.1 same
  have ff : sx_quiet Q f f := fun t r h => il_reverse w nf q t r ((fe t r).mp h)
  have fo := il_joint w f o q ff (fun t _ => z t) (fun t _ => z t)
  exact nf fun t h => z t ((fo t).mp h)

/-- First move the predecessor of f onto the axis. The image of f must
    meet an axial probe, so a second local turn brings f onto the axis. -/
theorem il_rotate (w : il_raw Q e o f M P) :
    ∃ b D, Bridge Q Q D ∧ D f b ∧ Aligned Q e b := by
  obtain ⟨x,xf⟩ := w.2.1.2.1 f
  have xe := ((pmx_contact w.1 (il_step w) w.2.2.2.1).2 _ _ xf).mpr w.2.2.2.1
  obtain ⟨a,V,v,xa,_,_,p,ea⟩ := il_contact w x xe
  obtain ⟨y,fy⟩ := v.left f
  have ny : ¬ Origin Q y := fun zy => w.2.2.2.2.1 ((v.origin fy).mpr zy)
  have hit : ¬ sx_quiet Q e y := by
    intro ey
    have ya := oc_quiet w.1 p ea (il_reverse w ny ey)
    exact il_predecessor w xf (rr_quiet v.flip fy xa ya)
  obtain ⟨t,rt,yt⟩ := (pmx_decide w.1 (il_step w) w.2.2.2.1 y).resolve_right hit
  obtain ⟨_,_,r,et⟩ := il_active w (rw_align rt) (fun zt => zt y (w.1 _ _ yt))
  obtain ⟨b,U,u,yb,eb⟩ := lc_touch w.1 (il_contact w) r et yt
  exact ⟨b,_,rr_compose v u,⟨y,fy,yb⟩,eb⟩

/-- Pull the reference back along the constructed turn. This can change
    the name and scale of the transverse point, preserving its line. -/
theorem il_turn (w : il_raw Q e o f M P) : ∃ j D, dc_raw Q e o j M D P := by
  obtain ⟨b,D,d,fb,eb⟩ := il_rotate w
  obtain ⟨j,je⟩ := d.right e
  obtain ⟨H,J,p,eb'⟩ := il_active w eb (fun zb => w.2.2.2.2.1 ((d.origin fb).mpr zb))
  have r := ir_pair d.flip (rb_shift_back p)
  have fj : ir_push (fun x y => D y x) (fun x y => H y x) f j := ⟨b,e,fb,je,eb'⟩
  obtain ⟨sym,m,oe,q,_,s,g⟩ := w
  refine ⟨j,D,sym,m,oe,oc_quiet sym r fj q,d,je,?_,g⟩
  intro x u xu
  rcases s x u xu with hit|⟨xe,ax|⟨t,a,V,rt,ut,v,xa,ea⟩⟩
  · exact .inl hit
  · exact .inr ⟨xe,.inl ax⟩
  obtain ⟨k,rk,uk⟩ := rw_hit sym (rw_line.mpr (un_along r.1 fj (rw_align rt))) ut
  exact .inr ⟨xe,.inr ⟨k,a,V,rk,uk,v,xa,ea⟩⟩

#print axioms il_active
#print axioms il_contact
#print axioms il_reverse
#print axioms il_predecessor
#print axioms il_rotate
#print axioms il_turn
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
