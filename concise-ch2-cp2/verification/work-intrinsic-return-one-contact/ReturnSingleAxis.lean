import ReturnEntrySummary
import ReturnMotionBlank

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
/-- One shifted positive contact per radial label. -/
def sgl_axis (Q : X → X → Prop) (e o : X) :=
  ∀ a, Radial Q e a → a=o ∨ ∃ H J x y, pmv_pair Q H J ∧
    Chain H Q e x ∧ J x y ∧ ∀ z, Aligned Q e z → Q z y → z=a

theorem sgl_witness (p : pmv_pair Q H J) (hit : Chain H Q e x)
    (xy : J x y) (pin : ∀ z, Aligned Q e z → Q z y → z=a) :
    Chain H H e a ∧ Q a y ∧ ∀ z, SameRow Q a z → z=a := by
  obtain ⟨i,ei,ix⟩ := hit
  obtain ⟨z,iz⟩ := p.1.1 i
  have ez := (p.1.2.2 iz e).mp (p.1.aligned ei)
  have zy := p.2.2 iz xy ix
  obtain rfl := pin z ez zy
  refine ⟨⟨i,ei,iz⟩,zy,?_⟩
  intro w row
  obtain ⟨k,rk,kz⟩ := ez
  exact pin w ⟨k,rk,fun t => (kz t).trans (row t)⟩ ((row y).mp zy)

theorem sgl_reach (r : sgl_axis Q e o) :
    ∀ a, Radial Q e a → a=o ∨ ∃ H J, pmv_pair Q H J ∧ H e a := by
  intro a ra
  rcases r a ra with eq|⟨H,J,x,y,p,h,xy,pin⟩
  · exact .inl eq
  exact .inr ⟨_,_,pmv_join p p,(sgl_witness p h xy pin).1⟩

theorem sgl_distinct (sym : ∀ x y, Q x y → Q y x)
    (out : ¬ ∀ y, Aligned Q e y) (r : sgl_axis Q e o) : pj_axis Q e o := by
  intro a ra
  rcases r a ra with eq|⟨H,J,x,y,p,h,xy,pin⟩
  · exact .inl eq
  obtain ⟨ea,_,only⟩ := sgl_witness p h xy pin
  exact .inr ⟨⟨_,_,sc_double (pmv_reflect sym (sgl_reach r) out p),ea⟩,only⟩

theorem sgl_pin (h : cpx_base Q e o M) (p : sc_pair Q H J)
    (ea : Chain H H e a) (ek : Q e k) (kx : J k x) (xy : J x y) :
    Chain H Q e x ∧ ∀ z, Aligned Q e z → Q z y → z=a := by
  obtain ⟨_,ne,axis,_⟩ := ent_facts h
  have m := sc_double p
  have ay := (m.2.2 ea (show Chain J J k y from ⟨x,kx,xy⟩)).mp ek
  have ra := co_radial axis ne (m.1.aligned ea)
  have az {z} (ez : Aligned Q e z) :=
    total_aligned_flip ((m.1.2.2 ea z).mp (total_aligned_flip ez))
  obtain ⟨i,ei,_⟩ := ea
  exact ⟨⟨i,ei,(p.2.2 ei kx).mp ek⟩,fun _ ez zy => ent_row_pin h ra (ge_touch (az ez) ay zy)⟩

theorem sgl_required (h : cpx_base Q e o M) : sgl_axis Q e o := by
  obtain ⟨_,_,_,k,_,ek⟩ := ent_facts h
  obtain ⟨_,_,_,_,_,_,_,_,_,r⟩ := cpx_read h
  intro a ra
  rcases (rg_keep_axis r).2 a ra with eq|⟨H,J,p,_,ea⟩
  · exact .inl eq
  obtain ⟨x,kx⟩ := p.2.1.1 k
  obtain ⟨y,xy⟩ := p.2.1.1 x
  obtain ⟨hit,pin⟩ := sgl_pin h p ea ek kx xy
  exact .inr ⟨H,J,x,y,pmv_of p,hit,xy,pin⟩

#print axioms sgl_axis
#print axioms sgl_witness
#print axioms sgl_reach
#print axioms sgl_distinct
#print axioms sgl_pin
#print axioms sgl_required
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
