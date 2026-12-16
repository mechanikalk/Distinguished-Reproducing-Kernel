import ReturnContactBase
import ReturnPhaseLabDatum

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

/-- Every forward pair reflects incidence, and e has a positive reading. -/
theorem cpx_pairs (h : cpx_base Q e o M) :
    (∀ A B, pmv_pair Q A B → sc_pair Q A B) ∧ ∃ t, Q e t := by
  obtain ⟨sym,step,f,D,q,d,r,_⟩ := h
  have out := ge_off sym (pmv_live d (ex_live_e sym step)) q
  obtain ⟨b,be⟩ := (ex_contact_of sym step q).1
  exact ⟨fun _ _ => pmv_reflect sym (pmv_axis r) out,b,sym _ _ be⟩

/-- A pair witnessing distinct readings is produced by the base before
the cyclic test. The same positive column distinguishes the two outputs. -/
theorem cpx_witness (h : cpx_base Q e o M) (r : rg_recur Q M) :
    ∃ P J i j t, pmv_pair Q P J ∧ P e i ∧ J j e ∧ Q i t ∧ ¬ Q j t := by
  obtain ⟨P,J,i,j,p,ei,je,ne⟩ := phl_motion ⟨cpx_read h,r⟩
  obtain ⟨a,ea⟩ := (cpx_pairs h).2
  obtain ⟨t,at'⟩ := p.2.1.1 a
  have it := (p.2.2 ei at').mp ea
  have ji := (p.1.2.2 ei j).mp (p.2.1.aligned je)
  exact ⟨P,J,i,j,t,pmv_of p,ei,je,it,fun jt =>
    ne (ge_touch (total_aligned_flip ji) it jt)⟩

/-- Checking one common positive column at the two endpoints is enough.
The endpoints already lie on the same direction. -/
theorem cpx_compare (h : cpx_base Q e o M) (p : pmv_pair Q P J) :
    phl_read Q e P ↔ (∀ A B, pmv_pair Q A B →
      let T := fun x y => ∃ z, B z x ∧ P z y
      ∃ u v t, Chain T A e u ∧ Chain A T e v ∧ Q u t ∧ Q v t) := by
  obtain ⟨upgrade,t,et⟩ := cpx_pairs h
  have prep {A B} (m : sc_pair Q A B) :=
    sc_join (rb_shift_back (sc_swap h.1 m)) (upgrade P J p)
  constructor
  · intro test A B m
    have w := upgrade A B m
    obtain ⟨u,v,a,b,row⟩ := test A B w
    have s := sc_join (prep w) w
    obtain ⟨i,ti⟩ := s.2.1.1 t
    have ui := (s.2.2 a ti).mp et
    exact ⟨u,v,i,a,b,ui,(row i).mp ui⟩
  intro test A B m
  obtain ⟨u,v,k,a,b,uk,vk⟩ := test A B (pmv_of m)
  have eu := sc_join (prep m) m
  have ev := sc_join m (prep m)
  have uv := (ev.1.2.2 b u).mp (total_aligned_flip (eu.1.aligned a))
  exact ⟨u,v,a,b,ge_touch uv uk vk⟩

/-- For any available distinguishing pair, the single cyclic test is
equivalent to the full product condition at the given base. -/
theorem cpx_cycle (h : cpx_base Q e o M) (r : rg_recur Q M)
    (p : pmv_pair Q P J) (ei : P e i) (je : J j e) (it : Q i t) (jt : ¬ Q j t) :
    rdr_datum Q ↔ (∀ A B, pmv_pair Q A B →
      let T := fun x y => ∃ z, B z x ∧ P z y
      ∃ u v t, Chain T A e u ∧ Chain A T e v ∧ Q u t ∧ Q v t) :=
  (phl_marked ⟨cpx_read h,r⟩ ((cpx_pairs h).1 P J p) ei je
    (fun row => jt ((row t).mp it))).trans (cpx_compare h p)

#print axioms cpx_pairs
#print axioms cpx_witness
#print axioms cpx_compare
#print axioms cpx_cycle
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
