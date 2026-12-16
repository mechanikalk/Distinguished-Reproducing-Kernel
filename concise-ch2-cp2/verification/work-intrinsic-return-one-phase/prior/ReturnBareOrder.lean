import ReturnBareAxis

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
/-- Extend one successful square to every input and every choice of names. -/
theorem ls_faithful (base : cpx_base Q e o M)
    (p : sc_pair Q H J) (r : sc_pair Q P T)
    (ei : H e i) (ej : P e j) (ij : SameRow Q i j)
    (xu : H x u) (xv : P x v) : SameRow Q u v := by
  have old := cpx_read base
  obtain ⟨zero,turns,_⟩ := rdr_geometry old
  obtain ⟨sym,step,_,f,D,q,d,fe,_,axis⟩ := old
  have ne := ex_live_e sym step
  have nf : ¬ Origin Q f := fun z => ne ((d.origin fe).mp z)
  exact co_faithful sym zero ne (rg_keep_axis axis).1
    (ge_off sym nf q) turns.1 p r ne ei ej ij xu xv

theorem ls_image (base : cpx_base Q e o M)
    (p : sc_pair Q P T) (eb : P e b) : Radial Q e b ∧ b≠o := by
  obtain ⟨zero,ne,axis,k,_,ek⟩ := ent_facts base
  exact ⟨co_radial axis ne (p.1.aligned eb),
    fun eq => (sc_origin p eb).mpr (eq.symm ▸ zero) _ ek⟩

/-- Only the first edge e → i of H must repeat at b. A witness may
    depend on b. No particular action from e to b is prescribed. -/
def ls_repeat (Q : X → X → Prop) (e o i : X) (H : X → X → Prop) :=
  ∀ b, Radial Q e b → b=o ∨
    ∃ P T c, pmv_pair Q P T ∧ P e b ∧ P i c ∧ H b c

theorem ls_commute (base : cpx_base Q e o M)
    (p : sc_pair Q H J) (ei : H e i) (rep : ls_repeat Q e o i H)
    (r : sc_pair Q P T) : rs_natural Q H P := by
  intro x y u v t xu xy yt uv
  obtain ⟨b,eb⟩ := r.1.1 e
  obtain ⟨rb,ne⟩ := ls_image base r eb
  obtain ⟨A,B,c,m,ae,ac,hc⟩ := (rep b rb).resolve_left ne
  obtain ⟨d,pd⟩ := r.1.1 i
  have cd := ls_faithful base ((cpx_pairs base).1 _ _ m) r ae eb (fun _ => Iff.rfl) ac pd
  exact ls_faithful base (sc_join r p) (sc_join p r) ⟨b,eb,hc⟩ ⟨i,ei,pd⟩ cd
    ⟨y,xy,yt⟩ ⟨u,xu,uv⟩

/-- Commutation on rows passes to the square, including with repeated names. -/
theorem ls_twice (p : sc_pair Q H J) (r : sc_pair Q P T)
    (h : rs_natural Q H P) : rs_natural Q (Chain H H) P := by
  rintro x y u v t ⟨a,xa,au⟩ xy ⟨b,yb,bt⟩ uv
  obtain ⟨c,ac⟩ := r.1.1 a
  obtain ⟨d,cd⟩ := p.1.1 c
  have bc := h xa xy yb ac
  have td := (ge_rows p bt cd).mp bc
  have dv := h au ac cd uv
  exact fun k => (td k).trans (dv k)

/-- A square reaching a generates the action of any other motion
    reaching a, up to indistinguishable names on every row. -/
theorem ls_promote (base : cpx_base Q e o M)
    (p : sc_pair Q H J) (ei : H e i) (ia : H i a) (rep : ls_repeat Q e o i H)
    (m : sc_pair Q A B) (ea : A e a)
    (r : sc_pair Q P T) : rs_natural Q A P := by
  intro x y u v t xu xy yt uv
  have hh := sc_join p p
  obtain ⟨c,xc⟩ := hh.1.1 x
  obtain ⟨d,yd⟩ := hh.1.1 y
  obtain ⟨w,cw⟩ := r.1.1 c
  have cu := ls_faithful base hh m ⟨i,ei,ia⟩ ea (fun _ => Iff.rfl) xc xu
  have td := ls_faithful base m hh ea ⟨i,ei,ia⟩ (fun _ => Iff.rfl) yt yd
  have dw := ls_twice p r (ls_commute base p ei rep r) xc xy yd cw
  have wv := (ge_rows r cw uv).mp cu
  exact fun k => (td k).trans ((dw k).trans (wv k))

#print axioms ls_faithful
#print axioms ls_image
#print axioms ls_repeat
#print axioms ls_commute
#print axioms ls_twice
#print axioms ls_promote
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
