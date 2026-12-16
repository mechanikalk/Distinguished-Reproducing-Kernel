import ReturnEntryDetect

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

/-- The candidate comparison is a relation on the labels themselves.
Its value is represented by a cell of the reference row. -/
def ent_kernel (Q : X → X → Prop) (e x y t : X) :=
  Radial Q e t ∧ ent_same Q x y e t

theorem ent_zero (h : cpx_base Q e o M) (rt : Radial Q e t)
    (off : ∀ H J, pmv_pair Q H J → ¬ Chain H Q e t) : t=o := by
  obtain ⟨zero,_,axis,k,rk,ek⟩ := ent_facts h
  rcases axis t rt with eq|⟨⟨A,_,p,et⟩,_⟩
  · exact eq
  obtain ⟨B,_,m,ek'⟩ := ((axis k rk).resolve_left
    (fun eq => zero e (eq ▸ h.1 _ _ ek))).1
  have q := sc_swap h.1 (sc_join (rb_shift_back m) p)
  obtain ⟨a,ea⟩ := q.1.1 e
  exact (off _ _ (pmv_of q) ⟨a,ea,(q.2.2 ea (show Chain (fun x y => B y x) A k t from ⟨e,ek',et⟩)).mp ek⟩).elim

theorem ent_total (h : cpx_base Q e o M) (x y : X) : ∃ t, ent_kernel Q e x y t := by
  obtain ⟨zero,ne,axis,k,rk,ek⟩ := ent_facts h
  rcases ent_detect h x y with ⟨H,J,p,hit⟩|off
  · obtain ⟨i,ei⟩ := p.1.1 e
    obtain ⟨t,kt⟩ := p.2.1.1 k
    have rt := co_radial axis ne ((p.2.1.2.2 kt e).mp ⟨k,rk,fun _ => Iff.rfl⟩)
    exact ⟨t,rt,(ent_value h p hit).mpr ⟨i,ei,p.2.2 ei kt ek⟩⟩
  refine ⟨o,zero_axis zero,?_⟩
  intro H J p
  exact ⟨fun z => (off H J p z).elim,fun ⟨a,_,ao⟩ => (zero a (h.1 _ _ ao)).elim⟩

theorem ent_pin (h : cpx_base Q e o M) (rt : Radial Q e t) (ru : Radial Q e u)
    (same : ent_same Q e t e u) : t=u := by
  obtain ⟨zero,_,axis,_⟩ := ent_facts h
  rcases ent_detect h e t with ⟨H,J,p,hit⟩|off
  · obtain ⟨a,ea,at'⟩ := hit
    have au := (ent_row ((cpx_pairs h).1 H J p) ea).mp
      ((same H J p).mp ⟨a,ea,at'⟩)
    have ta := h.1 _ _ at'
    have ua := h.1 _ _ au
    obtain ⟨⟨_,_,m,et⟩,pin⟩ := (axis t rt).resolve_left (fun eq => zero a (eq ▸ ta))
    obtain ⟨⟨_,_,n,eu⟩,_⟩ := (axis u ru).resolve_left (fun eq => zero a (eq ▸ ua))
    exact (pin _ (ge_touch (ge_same_direction m n et eu) ta ua)).symm
  exact (ent_zero h rt off).trans (ent_zero h ru
    (fun H J p hit => off H J p ((same H J p).mpr hit))).symm

theorem ent_unique (h : cpx_base Q e o M)
    (u : ent_kernel Q e x y a) (v : ent_kernel Q e x y b) : a=b :=
  ent_pin h u.1 v.1 (fun _ _ p => (u.2 _ _ p).symm.trans (v.2 _ _ p))

/-- Normalization and existence force the comparison. This statement
does not assume a field, roots, numerical entries or any cycle law. -/
theorem ent_normal (h : cpx_base Q e o M) :
    (∀ x y, ∃ t, ent_kernel Q e x y t ∧ ∀ z, ent_kernel Q e x y z → z=t) ∧
    (∀ t, Radial Q e t → ent_kernel Q e e t t) ∧
    (∃ k, Radial Q e k ∧ ∀ x y, Q x y ↔ ent_kernel Q e x y k) ∧
    (∀ x y, ent_kernel Q e x y o ↔ ∀ H J, pmv_pair Q H J → ¬ Chain H Q x y) := by
  obtain ⟨zero,_,_,k,rk,ek⟩ := ent_facts h
  refine ⟨?_,fun t rt => ⟨rt,ent_equiv.1 e t⟩,⟨k,rk,?_⟩,?_⟩
  · intro x y
    obtain ⟨t,r⟩ := ent_total h x y
    exact ⟨t,r,fun _ s => ent_unique h s r⟩
  · exact fun x y => ⟨fun xy => ⟨rk,(ent_cell h xy).mpr ek⟩,fun v => (ent_forget v.2).mpr ek⟩
  intro x y
  constructor
  · intro s H J p hit
    obtain ⟨a,_,ao⟩ := (s.2 H J p).mp hit
    exact zero a (h.1 _ _ ao)
  intro off
  exact ⟨zero_axis zero,fun H J p => ⟨fun hit => (off H J p hit).elim,
    fun ⟨a,_,ao⟩ => (zero a (h.1 _ _ ao)).elim⟩⟩

#print axioms ent_kernel
#print axioms ent_zero
#print axioms ent_total
#print axioms ent_pin
#print axioms ent_unique
#print axioms ent_normal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
