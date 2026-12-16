import ReturnMeetStillExchange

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


theorem mt_st_bridge (d : mt_st_dir Q e o) (h : Bridge Q Q D)
    (ea : D e a) (ob : D o b) : mt_st_dir Q a b := by
  obtain ⟨ee,oe,oo,⟨u,ou⟩,miss,axis,answers⟩ := d
  obtain ⟨v,uv⟩ := h.left u
  refine ⟨(h.edge ea ea).mp ee,fun ba => oe ((h.edge ob ea).mpr ba),
    fun bb => oo ((h.edge ob ob).mpr bb),⟨_,(h.edge ob uv).mp ou⟩,?_,?_,?_⟩
  · rintro ⟨x,ax,bx⟩
    obtain ⟨y,yx⟩ := h.right x
    exact miss ⟨_,(h.edge ea yx).mpr ax,(h.edge ob yx).mpr bx⟩
  · intro x rx
    obtain ⟨y,yx,_,ry⟩ := h.flip.ray ea rx
    exact (axis y ry).imp (ir_push_row h yx ea).mp (ir_push_row h yx ob).mp
  intro x
  obtain ⟨y,yx⟩ := h.right x
  exact (answers y).imp (h.edge yx ea).mp (Or.imp (h.edge yx ob).mp (rr_quiet h ea yx))

/-- Every point belongs to a two-label direction. Each such direction
admits a parallel three-cycle built from conjugates of the displacement. -/
theorem mt_st_supply (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (free : ¬ M e e) (contactO : ∃ t, Q o t) (turns : co_turns Q e o)
    (miss : ¬ ∃ z, Q e z ∧ Q o z) (fixed : rb_still Q e) :
    mt_st_dir Q e o ∧ (∀ x, ¬ Origin Q x) ∧
    (∀ x, ∃ a b, mt_st_dir Q a b ∧ (x=a ∨ x=b)) ∧
    (∀ a b, mt_st_dir Q a b → ∃ M, mt_st_rot Q M ∧ ∀ x y, M x y → ¬ Same Q a x y) := by
  obtain ⟨axis,spin,ee,no,oo,eo,live,cases',_,_⟩ := mt_st_frame sym step free contactO turns miss fixed
  have d : mt_st_dir Q e o := by
    refine ⟨ee,no,oo,live,miss,?_,cases'⟩
    intro x rx
    rcases axis _ rx with eq|eq
    · subst x
      exact .inl (fun _ => Iff.rfl)
    subst x
    exact .inr (fun _ => Iff.rfl)
  have cover (x : X) : ∃ a b, mt_st_dir Q a b ∧ (x=a ∨ x=b) := by
    obtain ⟨D,y,g,xy,c⟩ := spin x
    rcases c with eq|eq
    · subst y
      obtain ⟨b,bo⟩ := g.right o
      exact ⟨x,b,mt_st_bridge d g.flip xy bo,.inl rfl⟩
    subst y
    obtain ⟨a,ae⟩ := g.right e
    exact ⟨a,x,mt_st_bridge d g.flip ae xy,.inr rfl⟩
  refine ⟨d,?_,cover,?_⟩
  · intro x nx
    obtain ⟨a,b,l,c⟩ := cover x
    rcases c with eq|eq
    · exact nx a (eq.symm ▸ l.1)
    obtain ⟨t,bt⟩ := l.2.2.2.1
    exact nx t (eq.symm ▸ bt)
  intro a b dir
  obtain ⟨N,n,ab,ba⟩ := mt_st_swap sym d spin step.1 eo step.2.1 dir
  obtain ⟨t,bt⟩ := dir.2.2.2.1
  obtain ⟨x,y,r,c⟩ := cover t
  obtain ⟨U,u,xy,yx⟩ := mt_st_swap sym d spin step.1 eo step.2.1 r
  rcases c with eq|eq
  · subst t
    exact mt_st_product sym dir n ab ba u xy yx (sym _ _ bt)
      (fun yb => r.2.2.2.2.1 ⟨b,sym _ _ bt,yb⟩)
  subst t
  exact mt_st_product sym dir n ab ba u yx xy (sym _ _ bt)
    (fun xb => r.2.2.2.2.1 ⟨b,xb,sym _ _ bt⟩)

#print axioms mt_st_bridge
#print axioms mt_st_supply
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
