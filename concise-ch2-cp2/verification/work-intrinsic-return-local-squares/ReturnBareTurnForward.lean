import ReturnBareTurnFull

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

/-- The local turn needs only a forward contact map and a second
    forward contact map whose composite is a line motion. No marked
    return or inverse relation is prescribed for the second map. -/
def wt_relay (Q D : X → X → Prop) :=
  (∀ a, ∃ b, D b a) ∧
  (∀ {a b c d}, D a c → D b d → Q a b → Q c d) ∧
  ∃ B, (∀ a, ∃ b, B a b) ∧
    (∀ {a b c d}, B a c → B b d → Q a b → Q c d) ∧
    LineMotion Q (Chain D B)

theorem wt_relay_of (d : Bridge Q Q D) (xy : D x y) : wt_relay Q D := by
  obtain ⟨_,onto,pos,B,_,tot,back,line⟩ := pmv_turn_of d xy
  exact ⟨onto,@pos,B,tot,@back,line⟩

theorem wt_bridge (sym : ∀ x y, Q x y → Q y x) (r : sgl_axis Q e o)
    (outside : ¬ ∀ y, Aligned Q e y) (v : wt_relay Q V) : Bridge Q Q V := by
  obtain ⟨onto,pos,B,tot,back,line⟩ := v
  have p : pmv_pair Q (Chain V B) (Chain V B) :=
    ⟨line,line,fun ⟨_,l,r⟩ ⟨_,s,t⟩ q => back r t (pos l s q)⟩
  have both := pmv_reflect sym (sgl_reach r) outside p
  refine ⟨?_,onto,?_⟩
  · intro a
    obtain ⟨_,b,ab,_⟩ := line.1 a
    exact ⟨b,ab⟩
  intro a b c d ac bd
  obtain ⟨u,cu⟩ := tot c
  obtain ⟨v,dv⟩ := tot d
  have au : Chain V B a u := ⟨c,ac,cu⟩
  have bv : Chain V B b v := ⟨d,bd,dv⟩
  exact ⟨pos ac bd,fun cd => (both.2.2 au bv).mpr (back cu dv cd)⟩

/-- The local image need only agree in all contacts with an axial label. -/
def wt_step (Q : X → X → Prop) (e f : X) (M : X → X → Prop) :=
  ∀ x u, M x u →
    (∃ t, Radial Q e t ∧ Q u t) ∨ Q x e ∧
      (Radial Q e x ∨
        ∃ t a V, Radial Q f t ∧ Q u t ∧ wt_relay Q V ∧ V x a ∧ Aligned Q e a)

theorem wt_forward_iff (sym : ∀ x y, Q x y → Q y x)
    (m : pmx_map Q M) (oe : M o e) (r : sgl_axis Q e o) (q : sx_quiet Q e f) :
    pmv_turn Q D f e ∧ wt_step Q e f M ↔ Bridge Q Q D ∧ D f e ∧ ws_step Q e f M := by
  constructor
  · rintro ⟨h,test⟩
    have step : pmx_step Q e o M :=
      ⟨m,oe,fun x u xu => (test x u xu).elim Or.inr (fun v => .inl v.1)⟩
    have out := ge_off sym (pmv_live h (pmx_live sym step)) q
    refine ⟨pmv_bridge sym (sgl_reach r) out h,h.1,?_⟩
    intro x u xu
    rcases test x u xu with hit|⟨xe,rx|⟨t,a,V,rt,ut,v,xa,b,rb,ba⟩⟩
    · exact .inl hit
    · exact .inr ⟨xe,.inl rx⟩
    have g := wt_bridge sym r out v
    exact .inr ⟨xe,.inr ⟨t,b,_,rt,ut,compose_bridge g (dc_rows sym),
      ⟨a,xa,fun _ => (ba _).symm⟩,rb⟩⟩
  rintro ⟨d,fe,step⟩
  refine ⟨pmv_turn_of d fe,?_⟩
  intro x u xu
  rcases step x u xu with hit|⟨xe,rx|⟨t,a,V,rt,ut,v,xa,ra⟩⟩
  · exact .inl hit
  · exact .inr ⟨xe,.inl rx⟩
  exact .inr ⟨xe,.inr ⟨t,a,V,rt,ut,wt_relay_of v xa,xa,a,ra,fun _ => Iff.rfl⟩⟩

theorem wt_forward_return (sym : ∀ x y, Q x y → Q y x)
    (m : pmx_map Q M) (oe : M o e) (r : wt_axis Q e o D)
    (q : sx_quiet Q e f) (d : pmv_turn Q D f e) (split : wt_step Q e f M) :
    cpx_base Q e o M ∧ Bridge Q Q D ∧
      ∀ x y u v, D x u → D y v → ent_same Q x y u v := by
  obtain ⟨v,fe,step⟩ := (wt_forward_iff sym m oe (wt_forget r) q).mp ⟨d,split⟩
  exact ⟨wt_stage sym m oe r q v fe step,v,wt_restore sym m oe r q v fe step⟩

#print axioms wt_relay
#print axioms wt_relay_of
#print axioms wt_bridge
#print axioms wt_step
#print axioms wt_forward_iff
#print axioms wt_forward_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
