import ReturnSingleAxis
import ReturnContactLabPin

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
/-- Equality of two self-comparisons forces a simultaneous motion
at the axial contact, before testing any return of products. -/
theorem sgl_unit (h : cpx_base Q e o M) (rk : Radial Q e k) (ke : Q k e) :
    ent_same Q e e k k ↔ ∃ G, pmv_pair Q G G ∧ G e k := by
  obtain ⟨zero,_,axis,_⟩ := ent_facts h
  constructor
  · intro same
    obtain ⟨⟨H,J,p,ek⟩,_⟩ := (axis _ rk).resolve_left (fun eq => zero e (eq ▸ ke))
    obtain ⟨j,ej⟩ := p.2.1.1 e
    obtain ⟨i,ki,ik⟩ := (same H J (pmv_of p)).mp ⟨k,ek,ke⟩
    have other := sc_swap h.1 p
    have ij := (p.2.2 ki ej).mp ke
    have agree := ge_touch (ge_same_direction p other ek ej) (h.1 _ _ ik) (h.1 _ _ ij)
    have ne' : ¬ Origin Q e := fun z => z k (h.1 _ _ ke)
    obtain ⟨_,turns,_⟩ := rdr_geometry (cpx_read h)
    obtain ⟨sym,step,f,D,q,d,_⟩ := pmx_restore h
    have out := ge_off sym (pmv_live d (pmx_live sym step)) q
    refine ⟨H,⟨p.1,p.1,?_⟩,ek⟩
    intro x y u v xu yv xy
    obtain ⟨w,yw⟩ := p.2.1.1 y
    have row := co_faithful sym zero ne' axis out turns.1 p other ne' ek ej agree yv yw
    exact sym _ _ ((row u).mpr (sym _ _ ((p.2.2 xu yw).mp xy)))
  rintro ⟨G,g,ek⟩
  obtain ⟨i,ki⟩ := g.1.1 k
  exact (ent_value h g (show Chain G Q e e from ⟨k,ek,ke⟩)).mpr ⟨i,ki,g.2.2 ki ek ke⟩

/-- Only the two diagonal entries at a displacement into the blank row. -/
theorem sgl_calibrate (h : cpx_base Q e o M) :
    rg_recur Q M ↔ ∀ k, M k o → ent_same Q e e k k := by
  obtain ⟨zero,ne,axis,_⟩ := ent_facts h
  obtain ⟨sym,step,f,D,q,d,r,turn⟩ := pmx_restore h
  have contact {x} (xo : M x o) : Q x e :=
    (step.2.2 _ _ xo).resolve_right fun ⟨i,_,oi⟩ => zero i oi
  have radial {x} (xo : M x o) : Radial Q e x :=
    rcl_pin h step q d r turn xo (contact xo) (fun i _ => zero i)
  constructor
  · intro recur k ko
    obtain ⟨G,g,i,ei,ie⟩ := (ent_diagonal h).mp recur
    have ri := co_radial axis ne (g.1.aligned ei)
    obtain rfl := ent_pin h (radial ko) ri ((ent_cell h (sym _ _ (contact ko))).mpr (sym _ _ ie))
    exact (sgl_unit h (radial ko) ie).mpr ⟨G,g,ei⟩
  intro atZero
  obtain ⟨k,ko⟩ := step.1.2.1 o
  obtain ⟨G,g,ek⟩ := (sgl_unit h (radial ko) (contact ko)).mp (atZero k ko)
  exact (ent_diagonal h).mpr ⟨G,g,k,ek,contact ko⟩

#print axioms sgl_unit
#print axioms sgl_calibrate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
