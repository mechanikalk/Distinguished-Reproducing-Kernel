import ReturnProbeOrbit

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

/-- A motion with a fixed label and a recurring positive comparison
absent at that label cannot move the origin. Translate the fixed label
to the origin and transfer the recurring reading along its direction. -/
theorem rg_centre (g : cf_seed Q e o M) (p : Generation.Parallel Q P)
    (xx : P x x) (yz : P y z) (yk : Q y k) (zk : Q z k) (miss : ¬ Q x k)
    (ob : P o b) : b=o := by
  obtain ⟨T,r,ox⟩ := cf_move g x
  let H := fun i j => ∃ l, Chain T P i l ∧ T j l
  have h : Generation.Parallel Q H := parallel_join (chain_parallel r p) r
  have oo : H o o := ⟨x,⟨x,ox,xx⟩,ox⟩
  obtain ⟨a,ay⟩ := r.onto y
  obtain ⟨c,cz⟩ := r.onto z
  have ac : H a c := ⟨z,⟨y,ay,yz⟩,cz⟩
  have nk : ¬ Origin Q k := fun n => n y (g.1 _ _ yk)
  have eq := (r.compare nk ay cz).mpr (rb_shift_meet g.1 yk zk)
  apply (cf_classify g b).1.mp
  intro i bi
  have hit : ¬¬ ∃ t, Radial Q k t ∧ Q a t := by
    intro no
    have silent : Same Q k a o :=
      fun t rt => ⟨fun at' => (no ⟨t,rt,at'⟩).elim,fun ot => ((cf_empty g).1 t ot).elim⟩
    exact miss (((r.compare nk ay ox).mp silent k (.inl rfl)).mp yk)
  apply hit
  rintro ⟨t,rt,at'⟩
  have row := ge_touch (cf_aligned g h oo ac) at' ((eq t rt).mp at')
  obtain ⟨u,uo⟩ := r.onto o
  obtain ⟨v,vb⟩ := r.onto b
  have uv : H u v := ⟨b,⟨o,uo,ob⟩,vb⟩
  have same := cf_centred g h oo (fun n => n t at') ac row uv
  exact (cf_empty g).1 i ((dc_parallel_row g.1 r uo vb same i).mpr bi)

/-- At a stationary label ask for just one positive comparison elsewhere
that the label lacks and that returns after two steps. -/
def rg_recur (Q M : X → X → Prop) :=
  ∀ x, M x x → ∃ y z w k, M y z ∧ M z w ∧ Q y k ∧ Q w k ∧ ¬ Q x k

theorem rg_stop (g : cf_seed Q e o M) (r : rg_recur Q M) (xx : M x x) :
    M e o ∧ Q e e := by
  obtain ⟨y,z,w,k,yz,zw,yk,wk,miss⟩ := r x xx
  obtain ⟨b,eb⟩ := g.2.1.1.total e
  have bo := rg_centre g (chain_parallel g.2.1.1 g.2.1.1)
    (x:=x) ⟨x,xx,xx⟩ (y:=y) (z:=w) ⟨z,yz,zw⟩ yk wk miss (b:=b) ⟨e,g.2.1.2.1,eb⟩
  subst b
  exact ⟨eb,(g.2.1.2.2 _ _ eb).resolve_right (fun ⟨k,_,ok⟩ => (cf_empty g).1 _ ok)⟩

/-- A single recurring comparison in the stationary case yields
the old orbit calibration, with no simultaneous motion supplied. -/
theorem rg_orbit (g : cf_seed Q e o M) (turns : co_turns Q e o) (r : rg_recur Q M) :
    ∃ G a, sc_pair Q G G ∧ G e a ∧ Q e a := by
  apply (pc_static g).mpr
  obtain ⟨b,eb⟩ := g.2.1.1.total e
  rcases (cf_classify g b).2 with eq|⟨k,bk⟩
  · subst b
    exact .inl ((g.2.1.2.2 _ _ eb).resolve_right (fun ⟨t,_,ot⟩ => (cf_empty g).1 _ ot))
  have no (x : X) (_ : Radial Q e x) (xx : M x x) : False := by
    have row := dc_parallel_row g.1 g.2.1.1 eb (rg_stop g r xx).1 (fun _ => Iff.rfl)
    exact (cf_empty g).1 k ((row k).mp bk)
  exact .inr (cf_calibrated ⟨g.1,g.2.1,no,turns⟩)


theorem rg_from_orbit (g : cf_seed Q e o M)
    (orbit : ∃ G a, sc_pair Q G G ∧ G e a ∧ Q e a) : rg_recur Q M := by
  intro x xx
  rcases (pc_static g).mp orbit with ee|opp
  · have eo := (cf_reflect g ee).1
    refine ⟨e,o,e,e,eo,g.2.1.2.1,ee,ee,?_⟩
    intro xe
    have quiet : sx_quiet Q e o := fun t _ => (cf_empty g).1 t
    exact ((ex_contact_of g.1 g.2.1 quiet).2 x x xx).mp xe e (.inl rfl) xe
  obtain ⟨p,_,free⟩ := cf_translate g (ex_live_e g.1 g.2.1)
  obtain ⟨y,xy⟩ := p.total x
  exact (free _ _ xy ((pc_translate g).mp opp x x y xx xy)).elim

#print axioms rg_centre
#print axioms rg_recur
#print axioms rg_stop
#print axioms rg_orbit
#print axioms rg_from_orbit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
