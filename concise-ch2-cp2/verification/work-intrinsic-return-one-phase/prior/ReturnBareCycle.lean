import ReturnBareOrder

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

variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
variable {L : X → X → X → Prop}
/-- One choice of a repeated motion per radial destination suffices.
    Its witnesses at other points may depend on the chosen motion. -/
def ls_cycle (Q : X → X → Prop) (e o : X) :=
  ∀ a, Radial Q e a → a=o ∨
    ∃ H J i, pmv_pair Q H J ∧ H e i ∧ H i a ∧ ls_repeat Q e o i H

theorem ls_orders (base : cpx_base Q e o M) (cy : ls_cycle Q e o)
    (p : sc_pair Q A B) (r : sc_pair Q P T) : rs_natural Q A P := by
  obtain ⟨a,ea⟩ := p.1.1 e
  obtain ⟨ra,ne⟩ := ls_image base p ea
  obtain ⟨H,J,i,h,ei,ia,rep⟩ := (cy a ra).resolve_left ne
  exact fun xu xy yt uv => ls_promote base ((cpx_pairs base).1 H J h) ei ia rep
    p ea r xu xy yt uv

/-- The argument needs no recurrence or unit calibration. It restores
    the readings under independent left and right components. -/
theorem ls_every (base : cpx_base Q e o M) (cy : ls_cycle Q e o)
    (p : pmv_pair Q A B) (xu : A x u) (yv : B y v) : ent_same Q x y u v := by
  intro P T r
  have d := (cpx_pairs base).1 _ _ p
  have m := (cpx_pairs base).1 _ _ r
  obtain ⟨a,xa⟩ := m.1.1 x
  obtain ⟨b,ab⟩ := d.1.1 a
  obtain ⟨c,uc⟩ := m.1.1 u
  exact (ent_exact d m xa ab uc).mpr (ls_orders base cy d m xu xa ab uc) y v yv

theorem ls_repeat_of_orders (base : cpx_base Q e o M)
    (order : ∀ A B P T, sc_pair Q A B → sc_pair Q P T → rs_natural Q A P)
    (h : pmv_pair Q H J) (ei : H e i) : ls_repeat Q e o i H := by
  intro b rb
  rcases sgl_reach (sgl_required base) b rb with eq|⟨P,T,r,eb⟩
  · exact .inl eq
  obtain ⟨c,bc⟩ := h.1.1 b
  obtain ⟨d,id'⟩ := r.1.1 i
  have dc := order P T H J ((cpx_pairs base).1 _ _ r)
    ((cpx_pairs base).1 _ _ h) eb ei id' bc
  exact .inr ⟨_,_,_,wa_saturate r,⟨b,eb,fun _ => Iff.rfl⟩,⟨d,id',dc⟩,bc⟩

theorem ls_repeat_all (base : cpx_base Q e o M) (cy : ls_cycle Q e o)
    (h : pmv_pair Q H J) (ei : H e i) : ls_repeat Q e o i H :=
  ls_repeat_of_orders base (fun _ _ _ _ p r => ls_orders base cy p r) h ei

theorem ls_repeat_of_datum (base : cpx_base Q e o M) (ok : Concise.ContactInput.datum Q)
    (h : pmv_pair Q H J) (ei : H e i) : ls_repeat Q e o i H := by
  have good := pmx_contact_iff.mp (ent_iff.mp (sgl_iff.mp (sgl_literal.mp ok)))
  apply ls_repeat_of_orders base _ h ei
  intro A B P T m r x y u v t xu xy yt uv
  exact ent_orders good r m (x:=x) ⟨y,xy,yt⟩ ⟨u,xu,uv⟩

theorem ls_cycle_iff (fr : sgl_frame Q e o M) :
    ls_cycle Q e o ↔ Concise.ContactInput.datum Q := by
  have base := (ent_marked.mp (sgl_exact.mp fr)).1
  constructor
  · intro cy
    exact sgl_literal.mpr ⟨e,o,M,fr,fun _ d _ _ _ eu xv => ls_every base cy d eu xv⟩
  intro ok a ra
  rcases fr.2.2.2.1 a ra with eq|⟨H,J,x,y,p,h,xy,pin⟩
  · exact .inl eq
  obtain ⟨i,ei,ia⟩ := (sgl_witness p h xy pin).1
  exact .inr ⟨H,J,i,p,ei,ia,ls_repeat_of_datum base ok p ei⟩

#print axioms ls_cycle
#print axioms ls_orders
#print axioms ls_every
#print axioms ls_repeat_of_orders
#print axioms ls_repeat_all
#print axioms ls_repeat_of_datum
#print axioms ls_cycle_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
