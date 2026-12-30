import BZeTrace
import BZeForward
import BZeTraceStep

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
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- Choose the cost before the rows, the displacement and the old
    bound. One application of the opposite filter followed by the
    restoration at p² recovers the original signed first sums. -/
theorem bze_filter (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (two : IntrinsicSum Q e e v) (odd : ¬ SameRow Q p v)
    (hs : rc_count Q e o s) (sj : IntrinsicSum Q s e j)
    (pp : am_mul Q e o p p q) (qq : am_mul Q e o q q t)
    (qr : am_mul Q e o q t r) (large : Within Q e o r j) :
    ∃ l, rc_count Q e o l ∧
      ∀ a F G, BOData Q e o F → BOData Q e o G → Box Q e o a p → BEFilter Q e o p a F G →
        ∀ c d, rc_count Q e o c → am_mul Q e o l c d →
          BZcBand Q e o j s c G → BZcBand Q e o j s d F := by
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨g,three⟩ := add v e
  obtain ⟨b,hb,bg,trace⟩ := bze_trace w hp two odd three pp
  obtain ⟨i,be⟩ := add b e
  obtain ⟨u,ie⟩ := add i e
  have ue := (rc_add_step w three ((rc_add_step w two be).mpr ie)).mp bg
  obtain ⟨k,pe⟩ := add p e
  obtain ⟨x,kp⟩ := add k p
  have hx := count_add w (rc_succ hp.1 pe) hp.1 kp
  have hu := rc_succ (rc_succ hb be) ie
  have hj := rc_succ hs sj
  obtain ⟨y,xj,hy⟩ := bmo_pow w hx hj
  obtain ⟨z,uj,hz⟩ := bmo_pow w hu hj
  obtain ⟨l,hl,zy⟩ := cd_mul w hz hy
  refine ⟨l,hl,?_⟩
  intro a F G data out box rel c d hc lc band
  obtain ⟨m,n,H,mp,nb,mid,rev,even⟩ := trace a F G data out box rel
  obtain ⟨w',hw,yc⟩ := cd_mul w hy hc
  have step := bze_forward w out mid hp pp pe kp mp rev hs sj xj hc yc band
  exact bze_trace_step w data mid hp pp qq qr large hb be ie ue nb even hs sj uj hw
    (bhc_assoc w zy yc lc) step

#print axioms bze_filter
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
