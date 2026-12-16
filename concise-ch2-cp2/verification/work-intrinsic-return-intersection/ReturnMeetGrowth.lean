import ReturnMeetClean

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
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

/-- The parallel motion takes the reference axis to itself. If an
image shared a column with e, the input would agree with the origin on
that whole direction, whereas its paired motion supplies a hit there. -/
theorem mt_axis (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (st : co_stage Q e o) (rx : Radial Q e x) (xy : M x y) : Radial Q e y := by
  have zero := st.2.1
  rcases st.2.2.2.2 x rx with eq|⟨⟨_,_,p,ex⟩,_⟩
  · subst x
    have r := dc_parallel_row sym step.1 step.2.1 xy (fun _ => Iff.rfl)
    have h : y=e := co_distinct st (.inl rfl) (fun t => (r t).symm)
    exact .inl h.symm
  right
  rintro ⟨k,ek,yk⟩
  have same := (step.1.compare (fun h => h e (sym _ _ ek)) step.2.1 xy).mpr
    (rb_shift_meet sym ek yk)
  obtain ⟨u,ru,xu⟩ := (rb_contact_move (e:=k) sym p ex).mp ⟨k,.inl rfl,ek⟩
  exact zero u ((same _ ru).mpr xu)

theorem mt_separated (st : co_stage Q e o)
    (rx : Radial Q e x) (ry : Radial Q e y) (xk : Q x k) (yk : Q y k) : x=y := by
  obtain ⟨⟨_,_,p,ex⟩,pin⟩ := (st.2.2.2.2 x rx).resolve_left
    (fun eq => st.2.1 k (eq ▸ xk))
  obtain ⟨u,ru,uy⟩ := total_aligned_flip ((p.1.2.2 ex y).mp
    (total_aligned_flip ⟨y,ry,fun _ => Iff.rfl⟩))
  obtain rfl := ru.resolve_right (fun no => no ⟨k,xk,(uy k).mpr yk⟩)
  exact (pin y uy).symm

/-- In the next one or two steps the trial has to gain a column
on the reference axis. No search through an infinite path is used. -/
theorem mt_gain (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (free : ∀ x, Radial Q e x → ¬ M x x) (turns : co_turns Q e o)
    (rx : Radial Q e x) (xy : M x y) :
    ∃ z t, (z=y ∨ M y z) ∧ Radial Q e t ∧ Q z t ∧ ¬ Q x t := by
  have start := free e (.inl rfl)
  have st := mt_stage sym step start turns
  have zero := st.2.1
  have ry := mt_axis sym step st rx xy
  have hit := (co_resolve st e).resolve_right
    (fun s => zero e (((ex_contact_of sym step s).2 _ _ step.2.1).mpr s))
  rcases st.2.2.2.2 y ry with eq|⟨⟨_,_,p,ey⟩,_⟩
  · subst y
    obtain ⟨w,rw,ew⟩ := hit
    refine ⟨e,w,.inr step.2.1,rw,ew,?_⟩
    intro xw
    have xe := mt_separated st rx (.inl rfl) xw ew
    have contact := (step.2.2 _ _ xy).resolve_right fun ⟨t,_,ot⟩ => zero _ ot
    exact mt_clean sym step free turns e (xe ▸ contact)
  obtain ⟨t,rt,yt⟩ := (rb_contact_move (e:=e) sym p ey).mp hit
  refine ⟨y,t,.inl rfl,rt,yt,?_⟩
  intro xt
  have eq := mt_separated st rx ry xt yt
  subst y
  exact free x rx xy

theorem mt_growth (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (free : ∀ x, Radial Q e x → ¬ M x x) (turns : co_turns Q e o) : er_fresh Q e M := by
  intro x rx
  obtain ⟨y,xy⟩ := step.1.total x
  obtain ⟨z,t,h,_,zt,old⟩ := mt_gain sym step free turns rx xy
  refine ⟨z,t,?_,zt,old⟩
  intro P start next
  have py := next _ _ start xy
  exact h.elim (fun eq => eq.symm ▸ py) (next _ _ py)

theorem mt_growth_iff (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (turns : co_turns Q e o) :
    er_fresh Q e M ↔ ∀ x, Radial Q e x → ¬ M x x :=
  ⟨er_never sym step.1,fun free => mt_growth sym step free turns⟩

#print axioms mt_axis
#print axioms mt_separated
#print axioms mt_gain
#print axioms mt_growth
#print axioms mt_growth_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
