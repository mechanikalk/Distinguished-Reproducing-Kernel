import ReturnFrameShift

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


/-- A surviving transverse comparison gives commuting displacements
in both orders from every input, for each perpendicular bridge. -/
theorem cf_commute (g : uc_base Q e o M) (ef : sx_quiet Q e f)
    (d : Bridge Q Q D) (fe : D f e)
    (xy : M x y) (xz : ir_push (Reverse D) M x z)
    (yu : ir_push (Reverse D) M y u) (zv : M z v) : SameRow Q u v := by
  have st := uc_stage g
  have zero := st.2.1
  have live := ex_live_e g.1 g.2.1
  have nf : ¬ Origin Q f := fun t => live ((d.origin fe).mp t)
  obtain ⟨a,ea⟩ := d.left e
  have na : ¬ Origin Q a := fun t => live ((d.origin ea).mpr t)
  have ea' := rr_quiet d fe ea (co_reverse st nf ef)
  have sl {k : X} := gr_turn_slides (k:=k) g.1 zero (uc_step g) g.2.2.2.1 (co_axes st) (uc_initial g).1
  have m := sl nf ef
  have n := rb_slide_map d.flip ea (sl na ea')
  have low := (n.compare nf xz yu).mp (m.along xy)
  have high := (m.compare live xy zv).mp (n.along xz)
  have fv := link (flip low) (m.along zv)
  have ev := link (flip (n.along yu)) high
  have s := sx_graph g.1 zero live
  have ho := (s.origin _).mp zero
  have le := fun t => live ((s.origin _).mpr t)
  have lf := fun t => nf ((s.origin _).mpr t)
  have rot := gr_orient s st.2.2.2.1
  have ax := co_axes st
  have step := tr_move s (uc_step g)
  have test := tr_detect ho le ax rot (tr_layers s (uc_initial g).1)
    (tr_self (fun _ _ => links_swap) ho step) lf ((sc_transfer s).mp ef) le
    ((tr_resolve (fun _ _ => links_swap) ho step e).resolve_right
      (tr_self (fun _ _ => links_swap) ho step))
  obtain ⟨_,move,ou⟩ := rl_translate ho le ax rot step.1 step.2.1 u
  have row := detects_row test (fun _ _ => links_swap) ho lf le move ou
    ((s.same _ _ _).mp fv) ((s.same _ _ _).mp ev)
  exact fun t => (s _ _).trans ((row t).trans (s _ _).symm)

/-- A single square at the origin suffices. The transverse displacement
is the original displacement transported through the chosen bridge. -/
theorem cf_square (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (turns : co_turns Q e o) (ne : e≠o) (ef : sx_quiet Q e f)
    (d : Bridge Q Q D) (fe : D f e) :
    (∀ x, Radial Q e x → ¬ M x x) ↔
      ∃ u v, M f u ∧ ir_push (Reverse D) M e v ∧ SameRow Q u v := by
  have start := cf_moved sym step turns ne
  have st := mt_stage sym step start turns
  have live := ex_live_e sym step
  have nf : ¬ Origin Q f := fun t => live ((d.origin fe).mp t)
  obtain ⟨a,oa⟩ := d.left o
  have oo : D o o := ((mt_intersection sym step start turns).1 a |>.mp
    ((d.origin oa).mp st.2.1)) ▸ oa
  have of' : ir_push (Reverse D) M o f := ⟨o,e,oo,fe,step.2.1⟩
  have n := ir_parallel d.flip step.1
  constructor
  · intro free
    obtain ⟨u,fu⟩ := step.1.total f
    obtain ⟨v,ev⟩ := n.total e
    have g : uc_base Q e o M := ⟨sym,step,free,turns⟩
    have row := cf_commute g ef d fe step.2.1 of' ev fu
    exact ⟨u,v,fu,ev,fun t => (row t).symm⟩
  rintro ⟨u,v,fu,ev,row⟩
  have base : Same Q f o e :=
    fun t r => ⟨fun h => (st.2.1 t h).elim,fun h => (co_reverse st nf ef t r h).elim⟩
  have same := (n.compare nf of' ev).mp base
  obtain ⟨b,rb,eb⟩ := (co_resolve st e).resolve_right
    (fun q => st.2.1 e (((ex_contact_of sym step ef).2 _ _ step.2.1).mpr q))
  obtain ⟨t,tb,_,rt⟩ := d.flip.ray fe rb
  have ft := (d.edge fe tb).mpr eb
  exact (cf_local sym step turns ne ef d fe).mpr
    ⟨u,t,fu,rt,ft,(row t).mpr ((same t rt).mp ft)⟩

#print axioms cf_commute
#print axioms cf_square
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
