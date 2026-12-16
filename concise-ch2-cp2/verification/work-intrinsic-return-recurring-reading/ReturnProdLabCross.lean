import ReturnSquareReturn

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


/-- Two possibly different simultaneous motions return every row in both
orders if one composite repeats one positive comparison. -/
theorem pl_cycle (g : uc_base Q e o G) (p : sc_pair Q P P) (j : sc_pair Q J J)
    (xy : P x y) (yz : J y z) (xt : Q x t) (zt : Q z t) :
    (∀ {a b c}, P a b → J b c → SameRow Q a c) ∧
    (∀ {a b c}, J a b → P b c → SameRow Q a c) := by
  have st := uc_stage g
  obtain ⟨_,_,_,_,_,trial⟩ := g.2.2.2.2
  have out := co_outside st.1 trial (mt_ne g.2.1 (g.2.2.1 e (.inl rfl)))
  have twice := sc_join p j
  have xz : Chain P J x z := ⟨y,xy,yz⟩
  have eq := ge_touch (ge_same_direction (sc_refl Q) twice rfl xz) xt zt
  have all : ∀ {a b c}, P a b → J b c → SameRow Q a c :=
    fun ab bc => co_faithful st.1 st.2.1 (ex_live_e st.1 g.2.1) st.2.2.2.2 out
      g.2.2.2.1 (sc_refl Q) twice (fun zero => zero t xt) rfl xz eq rfl ⟨_,ab,bc⟩
  refine ⟨all,?_⟩
  intro a b c ab bc
  obtain ⟨w,cw⟩ := j.1.1 c
  exact (ge_rows j ab cw).mpr (all bc cw)

/-- If the crossing repeats with the transported action reversed both
times, two crossings of D still restore the original sense of H. -/
theorem pl_back (g : uc_base Q e o G) (d : sc_pair Q D D) (h : sc_pair Q H H)
    (j : sc_pair Q J J)
    (step : ∀ {a b c u v}, D a b → H b c → H u a → D u v → J c v)
    (inv : ∀ a b c, J a b → J b c → SameRow Q a c) :
    rs_natural Q (Chain D D) H := by
  rintro x y u v t ⟨a,xa,au⟩ xy ⟨b,yb,bt⟩ uv
  obtain ⟨c,ca⟩ := h.1.2.1 a
  obtain ⟨k,ck⟩ := d.1.1 c
  obtain ⟨l,bl⟩ := h.1.1 b
  have la := step yb bl xy xa
  have vk := step au uv ca ck
  obtain ⟨w,cw⟩ := j.1.1 c
  obtain ⟨r,wr⟩ := h.1.1 w
  obtain ⟨s,as'⟩ := j.1.1 a
  have wb := (ge_rows h wr bl).mpr (fun k =>
    ((uc_central g j inv h cw ca as' wr k).symm.trans (inv _ _ _ la as' k).symm))
  obtain ⟨q,kq⟩ := j.1.1 k
  obtain ⟨p,wp⟩ := d.1.1 w
  exact fun z => ((ge_rows d wp bt).mp wb z).symm.trans
    (((uc_central g j inv d cw ck kq wp z).symm).trans (inv _ _ _ vk kq z).symm)

/-- When the direction changes between passes the transported relation
conjugates H to its inverse. -/
theorem pl_alternate (h : sc_pair Q H H) (q : sc_pair Q T T)
    (rev : ∀ {a b c u v}, H a u → T a b → T u c → H c v → SameRow Q b v) :
    rs_natural Q (Chain T T) H := by
  rintro x y u v t ⟨a,xa,au⟩ xy ⟨b,yb,bt⟩ uv
  obtain ⟨c,bc⟩ := h.1.1 b
  obtain ⟨w,cw⟩ := q.1.1 c
  obtain ⟨s,ws⟩ := h.1.1 w
  have wv := (ge_rows h ws uv).mp ((ge_rows q cw au).mp
    (fun k => (rev xy xa yb bc k).symm))
  exact fun k => (rev bc bt cw ws k).trans (wv k)

#print axioms pl_cycle
#print axioms pl_back
#print axioms pl_alternate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

