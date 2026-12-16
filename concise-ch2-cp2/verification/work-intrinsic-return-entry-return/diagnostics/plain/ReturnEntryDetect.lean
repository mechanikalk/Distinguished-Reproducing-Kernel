import ReturnEntryPositive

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

/-- Produce the axis and an actual contact on it without any
choice of polarity or any return condition on products. -/
theorem ent_facts (h : cpx_base Q e o M) :
    Origin Q o ∧ e≠o ∧ pj_axis Q e o ∧ ∃ k, Radial Q e k ∧ Q e k := by
  have base := cpx_read h
  have zero := (rdr_geometry base).1
  obtain ⟨sym,step,_,_,_,_,_,_,_,keep⟩ := base
  have ne := ex_live_e sym step
  exact ⟨zero,fun eq => ne (eq.symm ▸ zero),(rg_keep_axis keep).1,
    (step.2.2 o e step.2.1).resolve_left (zero e)⟩

theorem ent_between (axis : pj_axis Q e o)
    (ra : Radial Q e a) (na : a≠o) (rb : Radial Q e b) (nb : b≠o) :
    ∃ P T, sc_pair Q P T ∧ P a b := by
  obtain ⟨⟨_,_,p,ea⟩,_⟩ := (axis _ ra).resolve_left na
  obtain ⟨⟨_,_,q,eb⟩,_⟩ := (axis _ rb).resolve_left nb
  exact ⟨_,_,sc_join (rb_shift_back p) q,e,ea,eb⟩

theorem ent_void (h : cpx_base Q e o M) (z : Origin Q x) :
    ∀ H J, pmv_pair Q H J → ¬ Chain H Q x y := by
  rintro H J p ⟨i,xi,iy⟩
  exact (sc_origin ((cpx_pairs h).1 H J p) xi).mp z y iy

/-- Every cell can be classified constructively as either having
a positive probe or giving no positive reading at all. -/
theorem ent_detect (h : cpx_base Q e o M) (x y : X) :
    (∃ H J, pmv_pair Q H J ∧ Chain H Q x y) ∨
      ∀ H J, pmv_pair Q H J → ¬ Chain H Q x y := by
  obtain ⟨zero,ne,axis,_⟩ := ent_facts h
  obtain ⟨a,D,d,xa,ea⟩ := (rdr_geometry (cpx_read h)).2.1.1 x
  obtain ⟨b,yb⟩ := d.left y
  have ra := co_radial axis ne ea
  rcases axis a ra with ao|⟨⟨_,_,p,pa⟩,pin⟩
  · exact .inr (ent_void h ((d.origin xa).mpr (ao.symm ▸ zero)))
  have na : a≠o := fun eq => ex_live_e h.1 h.2.1
    ((sc_origin p pa).mpr (eq.symm ▸ zero))
  obtain ⟨sym,step,f,_,q,_⟩ := pmx_restore h
  rcases pmx_decide sym step q b with ⟨k,rk,bk⟩|off
  · obtain ⟨_,_,m,ak⟩ := ent_between axis ra na rk (fun eq => zero b (eq ▸ sym _ _ bk))
    obtain ⟨z,zk⟩ := d.right k
    exact .inl ⟨_,_,pmv_of (ir_pair d.flip m),z,⟨a,k,xa,zk,ak⟩,
      (d.edge zk yb).mpr (sym _ _ bk)⟩
  right
  rintro H J m ⟨z,xz,zy⟩
  obtain ⟨w,zw⟩ := d.left z
  have pushed := ir_pair d ((cpx_pairs h).1 H J m)
  have aw : ir_push D H a w := ⟨x,z,xa,zw,xz⟩
  exact off w (co_radial axis ne ((pushed.1.2.2 aw e).mp ea)) ((d.edge yb zw).mp (sym _ _ zy))

#print axioms ent_facts
#print axioms ent_between
#print axioms ent_void
#print axioms ent_detect
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
