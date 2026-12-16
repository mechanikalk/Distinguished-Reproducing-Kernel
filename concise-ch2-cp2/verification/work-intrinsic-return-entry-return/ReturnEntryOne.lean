import ReturnEntryOverlap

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

/-- On an individual trial a single positive hit propagates to
the whole table. No recurrence or cyclic hypothesis is used. -/
theorem ent_one (base : cpx_base Q e o M)
    (move : pmv_pair Q D V) (probe : pmv_pair Q H J) :
    (∃ x y u v, D x u ∧ V y v ∧ Chain H Q x y ∧ Chain H Q u v) ↔
      ∀ x y u v, D x u → V y v → (Chain H Q x y ↔ Chain H Q u v) := by
  obtain ⟨upgrade,k,ek⟩ := cpx_pairs base
  have d := upgrade _ _ move
  have p := upgrade _ _ probe
  constructor
  · rintro ⟨x,y,u,v,xu,yv,⟨a,xa,ay⟩,b,ub,bv⟩ z t w l zw tl
    obtain ⟨i,ai⟩ := d.1.1 a
    have m := sc_join p d
    have n := sc_join d p
    have xi : Chain H D x i := ⟨a,xa,ai⟩
    have xb : Chain D H x b := ⟨u,xu,ub⟩
    have row := ge_touch (ge_same_direction m n xi xb) ((d.2.2 ai yv).mp ay) bv
    have live : ¬ Origin Q x := fun h => (sc_origin p xa).mp h y ay
    have old := cpx_read base
    obtain ⟨zero,turns,_⟩ := rdr_geometry old
    obtain ⟨sym,step,_,f,T,q,bridge,fe,_,r⟩ := old
    have ne := ex_live_e sym step
    have nf : ¬ Origin Q f := fun z => ne ((bridge.origin fe).mp z)
    obtain ⟨g,zg⟩ := p.1.1 z
    obtain ⟨c,gc⟩ := d.1.1 g
    obtain ⟨s,ws⟩ := p.1.1 w
    have agree := co_faithful sym zero ne (rg_keep_axis r).1 (ge_off sym nf q) turns.1
      m n live xi xb row (y:=z) (u:=c) (v:=s) ⟨g,zg,gc⟩ ⟨w,zw,ws⟩
    exact (ent_exact d p zg gc ws).mpr agree t l tl
  intro all
  obtain ⟨a,ea⟩ := p.1.1 e
  obtain ⟨y,ky⟩ := p.2.1.1 k
  obtain ⟨u,eu⟩ := d.1.1 e
  obtain ⟨v,yv⟩ := d.2.1.1 y
  have hit : Chain H Q e y := ⟨a,ea,(p.2.2 ea ky).mp ek⟩
  exact ⟨e,y,u,v,eu,yv,hit,(all e y u v eu yv).mp hit⟩

/-- Relabeling the probe always works. It is the requirement to
keep the same probe that has extra force. -/
theorem ent_relabel (d : sc_pair Q D V) (p : sc_pair Q H J) :
    let R := Chain (fun x y => D y x) (Chain H D)
    let S := Chain (fun x y => V y x) (Chain J V)
    sc_pair Q R S ∧ ∀ x y u v, D x u → V y v →
      (Chain H Q x y ↔ Chain R Q u v) := by
  intro R S
  have new : sc_pair Q R S := sc_join (rb_shift_back d) (sc_join p d)
  refine ⟨new,?_⟩
  intro x y u v xu yv
  obtain ⟨a,xa⟩ := p.1.1 x
  obtain ⟨b,ab⟩ := d.1.1 a
  have ub : R u b := ⟨x,xu,a,xa,ab⟩
  exact (ent_row p xa).trans ((d.2.2 ab yv).trans (ent_row new ub).symm)

theorem ent_identity : Chain Eq Q x y ↔ Q x y :=
  ⟨fun ⟨_,eq,zy⟩ => eq.symm ▸ zy,fun h => ⟨x,rfl,h⟩⟩

#print axioms ent_one
#print axioms ent_relabel
#print axioms ent_identity
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
