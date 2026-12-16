import ReturnReadingFrame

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

/-- A surviving transverse comparison forces translation. -/
theorem rdr_slide (g : cf_seed Q e o M) (s : tr_step Q e o M)
    (xy : M x y) (xz : IntrinsicSum Q e x z) : SameRow Q y z := by
  obtain ⟨p,oe,_⟩ := cf_translate g (ex_live_e g.1 g.2.1)
  obtain ⟨_,_,⟨f,u,v,q,uv,uf,vf⟩,_⟩ := s
  obtain ⟨w,wv⟩ := p.onto v
  have nf : ¬ Origin Q f := fun h => h u (g.1 _ _ uf)
  have wf := (cf_project g nf q wv f (.inl rfl)).mpr vf
  exact cf_rigid_contact g g.2.1.1 p g.2.1.2.1 oe uv wv uf wf xy xz

/-- Failure of radial growth has a witness. Growth rules out a stationary row anywhere. -/
theorem rdr_alternatives (h : rdr_base Q e o M) :
    (∃ x, Radial Q e x ∧ M x x) ∨
    (er_fresh Q e M ∧ ∀ x y, M x y → ¬ SameRow Q x y) := by
  obtain ⟨_,t,g⟩ := rdr_geometry h
  rcases gr_step_or h.1 h.2.1 g.2.2.1 t.1 with stop|survives
  · exact .inl stop
  have free (x y : X) (xy : M x y) (row : SameRow Q x y) : False := by
    obtain ⟨p,_,move⟩ := cf_translate g (ex_live_e h.1 h.2.1)
    obtain ⟨z,xz⟩ := p.total x
    exact move x z xz (fun i => (row i).trans (rdr_slide g survives xy xz i))
  exact .inr ⟨mt_growth h.1 h.2.1
    (fun x _ xx => free x x xx (fun _ => Iff.rfl)) t,free⟩

/-- A change and a return may be observed anywhere. Neither branch of
the test makes reference to fixed points. -/
theorem rdr_growth (h : rdr_base Q e o M) :
    rg_recur Q M ↔ er_fresh Q e M ∨
      ∃ y z w k, M y z ∧ M z w ∧ Q y k ∧ ¬ Q z k ∧ Q w k := by
  constructor
  · intro cal
    rcases rdr_alternatives h with ⟨x,_,xx⟩|live
    · obtain ⟨z,_,g⟩ := rdr_geometry h
      obtain ⟨eo,ee⟩ := rg_stop g cal xx
      exact .inr ⟨e,o,e,e,eo,h.2.1.2.1,ee,z e,ee⟩
    exact .inl live.1
  rintro (fresh|⟨y,z,w,k,yz,zw,yk,miss,wk⟩)
  · obtain ⟨_,turns,_⟩ := rdr_geometry h
    have b : uc_base Q e o M := ⟨h.1,h.2.1,er_never h.1 h.2.1.1 fresh,turns⟩
    exact (rdr_calibration h).mpr ((pc_static (cf_of_base b)).mpr (.inr (cf_calibrated b)))
  intro x xx
  refine ⟨y,z,w,k,yz,zw,yk,wk,?_⟩
  intro xk
  have same := (h.2.1.1.compare (fun a => a x (h.1 _ _ xk)) xx yz).mp
    (rb_shift_meet h.1 xk yk)
  exact miss ((same k (.inl rfl)).mp xk)

/-- A failed reading test freezes an entire history and forbids even
one positive reading that disappears for a single step and returns. -/
theorem rdr_frozen (h : rdr_base Q e o M) :
    ¬ rg_recur Q M ↔
      (∃ x, Radial Q e x ∧ M x x ∧ ∀ n y, gr_path M x n y → SameRow Q x y) ∧
      (∀ y z w k, M y z → M z w → Q y k → ¬ Q z k → Q w k → False) := by
  constructor
  · intro lost
    obtain ⟨x,r,xx⟩ := (rdr_alternatives h).resolve_right
      (fun live => lost ((rdr_growth h).mpr (.inl live.1)))
    refine ⟨⟨x,r,xx,?_⟩,fun y z w k a b c d f =>
      lost ((rdr_growth h).mpr (.inr ⟨y,z,w,k,a,b,c,d,f⟩))⟩
    intro n y path
    exact path (fun _ => SameRow Q x) (fun _ => Iff.rfl)
      (fun _ _ _ row uv => dc_parallel_row h.1 h.2.1.1 xx uv row)
  rintro ⟨⟨x,r,xx,_⟩,bad⟩ cal
  rcases (rdr_growth h).mp cal with fresh|⟨y,z,w,k,a,b,c,d,f⟩
  · exact er_never h.1 h.2.1.1 fresh x r xx
  exact bad y z w k a b c d f

#print axioms rdr_slide
#print axioms rdr_alternatives
#print axioms rdr_growth
#print axioms rdr_frozen
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
