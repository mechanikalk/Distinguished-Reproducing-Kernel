import BOStock

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {g A B E F J T U V W Y Z : X}
variable {L₀ R₀ : X → Prop}

/-- One divisor represents a position for every later test.
    The companion uses the negative product of its two positions. -/
def BOLabel (Q : X → X → Prop) (e o J f' r g : X) : Prop :=
  BTDivisor Q e o J g ∧ ∀ H, BNLaw Q e o H → H f' → (H r ↔ H g)

theorem bo_labels (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d)
    (arith : BWArithmetic Q e o n q a j k d c u A J E F)
    (points : BTPoints Q e o n q j k d c W u A J) :
    (∀ r, BOLeft Q e o d c r → ZRational Q e o r ∧ ∃ g, BOLabel Q e o J e r g) ∧
    (∀ r, BORight Q e o A J r → ZRational Q e o r ∧ ∃ g, BOLabel Q e o J F r g) := by
  constructor
  · rintro r ⟨nr,x,U,pt,xr⟩
    obtain ⟨g,dg,rep⟩ := (points.1 x U r pt xr nr).1
    exact ⟨zr_add w pt.1 (zr_whole w (.inl hd)) xr,g,dg,fun _ law _ => bt_by w law nr rep⟩
  rintro V ⟨nv,B,pt⟩
  obtain ⟨⟨Z,Y,v,T,U,chord⟩,all⟩ := arith.2.1 V B pt nv
  have vz := (all Z Y v T U chord).1
  have nz := chord.2.2.2.1
  obtain ⟨g,dg,rep⟩ := (points.2.1 V B Z Y v T U chord).1
  refine ⟨pt.1,g,dg,?_⟩
  intro H law hit
  rcases rep with left|right
  · exact bt_by w law nv left
  have zv := aq_comm w vz (zr_axis w chord.2.1.1)
  have same : H V ↔ H Z :=
    ⟨fun yes => (law.2 V Z F pt.1 nv yes vz).mpr hit,
     fun yes => (law.2 Z V F chord.2.1.1 nz yes zv).mpr hit⟩
  exact same.trans (bt_by w law nz right)

theorem bo_consume (w : rw_marked Q e o f M D P) (nj : ¬ SameRow Q J o)
    (stock : BOStock Q e o J L₀ b) (law : BNLaw Q e o L₀) (anchor : L₀ x)
    (hr : ZRational Q e o r) (nr : ¬ SameRow Q r o)
    (label : BOLabel Q e o J x r g) (miss : ¬ L₀ r) :
    ∃ t, IntrinsicSum Q t e b ∧ BOStock Q e o J (BNLift Q e o L₀ r) t := by
  have next := bn_lift w law hr nr
  have no := fun pass => miss ((label.2 L₀ law anchor).mpr pass)
  obtain ⟨s,rr,_⟩ := am_total w (zr_axis w hr) r
  have yes : BNLift Q e o L₀ r r := .inr ⟨s,rr,law.1 s ⟨r,hr,rr⟩⟩
  exact bo_remove w nj stock next (fun _ => Or.inl) label.1 no
    ((label.2 _ next (.inl anchor)).mp yes)

/-- The companion exchange product is one of its anchor classes. -/
theorem bo_negative (w : rw_marked Q e o f M D P) (hd : rc_count Q e o d)
    (hq : rc_count Q e o q) (qa : IntrinsicSum Q q a o)
    (qd : am_mul Q e o q d A) (Ad : am_mul Q e o A d J) (jf : IntrinsicSum Q J F o) :
    BNBase Q e o a F := by
  have h := zr_whole w (.inl hd)
  have ha := zr_neg w (zr_whole w (.inl hq)) qa
  obtain ⟨B,ad,bd⟩ := bw_opposite w qa qd Ad jf h
  have hB := zr_mul w ha h ad
  obtain ⟨s,bb,_⟩ := am_total w (zr_axis w hB) B
  have af := bhc_assoc w ad (aq_comm w bd (zr_axis w h)) bb
  exact .inr ⟨s,af,B,hB,bb⟩

#print axioms BOLabel
#print axioms bo_labels
#print axioms bo_consume
#print axioms bo_negative
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
