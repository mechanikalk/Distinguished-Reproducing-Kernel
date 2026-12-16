import ReturnBareRecovery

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

/-- The shift can be observed as a contact table on the same labels.
    A destination is a name whose incidence row is the observed row. -/
def pt_shift (Q B : X → X → Prop) (x u : X) := ∀ t, B x t ↔ Q u t

/-- Each shifted row is an incidence row and conversely. To test
    transport, use one positive destination contact in a direction
    on which the two input rows agree. -/
def pt_table (Q B : X → X → Prop) :=
  (∀ x, ∃ u, pt_shift Q B x u) ∧ (∀ u, ∃ x, pt_shift Q B x u) ∧
  ∀ {k x y t}, Radial Q k t → Same Q k x y → B x t → B y t

def pt_observe (Q : X → X → Prop) (e o f : X) (B D : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ pt_table Q B ∧ pt_shift Q B o e ∧
  sx_quiet Q e f ∧ Bridge Q Q D ∧ D f e ∧
  (∀ x, (∃ t, Radial Q e t ∧ B x t) ∨ Q x e ∧
    (Radial Q e x ∨ ∃ t a V, Radial Q f t ∧ B x t ∧ Bridge Q Q V ∧ V x a ∧ Radial Q e a)) ∧
  ls_grid Q e o (pt_shift Q B) D

theorem pt_table_map {B : X → X → Prop} (b : pt_table Q B) :
    pmx_map Q (pt_shift Q B) := by
  refine ⟨b.1,b.2.1,?_⟩
  intro k x y u v _ xu yv same t rt
  have rev : Same Q k y x := fun w rw => (same w rw).symm
  exact (xu t).symm.trans ((show B x t ↔ B y t from
    ⟨b.2.2 rt same,b.2.2 rt rev⟩).trans (yv t))

theorem pt_table_restore {B : X → X → Prop} (w : pt_observe Q e o f B D) :
    ls_marked Q e o f (pt_shift Q B) D := by
  obtain ⟨sym,b,oe,q,d,fe,step,g⟩ := w
  refine ⟨sym,pt_table_map b,oe,q,d,fe,?_,g⟩
  intro x u xu
  rcases step x with ⟨t,r,xt⟩|⟨xe,rx|⟨t,a,V,r,xt,v,xa,ra⟩⟩
  · exact .inl ⟨t,r,(xu t).mp xt⟩
  · exact .inr ⟨xe,.inl rx⟩
  exact .inr ⟨xe,.inr ⟨t,a,V,r,(xu t).mp xt,v,xa,ra⟩⟩

/-- The guard excluding silent directions is unnecessary. At a
    silent label, agreement on its direction is agreement everywhere. -/
theorem pt_unguarded (w : ls_marked Q e o f M D)
    (xu : M x u) (yv : M y v) (same : Same Q k x y) : Same Q k u v := by
  have base := ls_base w
  obtain ⟨zero,_,axis,_⟩ := ent_facts base
  obtain ⟨_,rot,_⟩ := rdr_geometry (cpx_read base)
  have stage : co_stage Q e o := ⟨w.1,zero,⟨M,base.2.1⟩,rot.1,axis⟩
  rcases co_split stage k with z|n
  · exact fun t _ => pmx_row w.1 w.2.1 xu yv (fun i => same i (.inr
      (fun ⟨j,kj,_⟩ => z j kj))) t
  exact w.2.1.2.2 n xu yv same

theorem pt_read (w : ls_marked Q e o f M D) (xu : M x u) :
    pt_shift Q (Chain M Q) x u := by
  intro t
  exact ⟨fun ⟨_,xv,h⟩ => (pmx_row w.1 w.2.1 xv xu (fun _ => Iff.rfl) t).mp h,
    fun h => ⟨u,xu,h⟩⟩

theorem pt_table_of (w : ls_marked Q e o f M D) :
    pt_observe Q e o f (Chain M Q) D := by
  have zero := (ent_facts (ls_base w)).1
  obtain ⟨sym,m,oe,q,d,fe,step,g⟩ := id w
  refine ⟨sym,⟨?_,?_,?_⟩,pt_read w oe,q,d,fe,?_,g.1,?_⟩
  · exact fun x => (m.1 x).imp (fun _ => pt_read w)
  · exact fun u => (m.2.1 u).imp (fun _ => pt_read w)
  · rintro k x y t rt same ⟨u,xu,ut⟩
    obtain ⟨v,yv⟩ := m.1 y
    exact ⟨v,yv,(pt_unguarded w xu yv same t rt).mp ut⟩
  · intro x
    obtain ⟨u,xu⟩ := m.1 x
    rcases step x u xu with ⟨t,r,ut⟩|⟨xe,rx|⟨t,a,V,r,ut,v,xa,ra⟩⟩
    · exact .inl ⟨t,r,u,xu,ut⟩
    · exact .inr ⟨xe,.inl rx⟩
    exact .inr ⟨xe,.inr ⟨t,a,V,r,⟨u,xu,ut⟩,v,xa,ra⟩⟩
  intro a ra
  rcases g.2 a ra with eq|⟨H,J,i,u,v,p,ei,ia,eu,iv,uv,cy,rep⟩
  · exact .inl eq
  refine .inr ⟨H,J,i,u,v,p,ei,ia,eu,iv,uv,?_,rep⟩
  intro ao
  obtain ⟨y,ay⟩ := m.1 a
  have yo := g.1 (zero_axis zero) (fun t => (pt_read w ay t).symm.trans (ao t))
  exact cy (yo ▸ ay)

theorem pt_observe_iff :
    Concise.ContactInput.squares Q ↔ ∃ e o B f D, pt_observe Q e o f B D := by
  apply ls_literal.trans
  exact ⟨fun ⟨e,o,M,f,D,w⟩ => ⟨e,o,_,f,D,pt_table_of w⟩,
    fun ⟨e,o,B,f,D,w⟩ => ⟨e,o,_,f,D,pt_table_restore w⟩⟩

#print axioms pt_shift
#print axioms pt_table
#print axioms pt_observe
#print axioms pt_table_map
#print axioms pt_table_restore
#print axioms pt_unguarded
#print axioms pt_read
#print axioms pt_table_of
#print axioms pt_observe_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
