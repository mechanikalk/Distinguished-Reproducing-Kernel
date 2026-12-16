import ReturnArithmeticOrigin
import ReturnRowLiteral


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

/-- The incoming row is an axial contact. Any other axial contact has that row. -/
theorem rt_incoming (w : rw_marked Q e o f M D P) (zero : Origin Q o) (ko : M k o) :
    Aligned Q e k ∧ Q k e ∧ ∀ a, Aligned Q e a → Q a e → SameRow Q k a := by
  have s := w.2.2.2.2.2.2.1
  obtain ⟨ke,h⟩ := (s k o ko).resolve_left (fun ⟨t,_,ot⟩ => zero t ot)
  have ak := h.resolve_right (fun ⟨t,_,_,_,ot,_⟩ => zero t ot)
  exact ⟨ak,ke,fun _ aa ae => rw_touch w.2.2.2.2.2.2.2 ak aa ke ae⟩

/-- A paired motion reaching a contact at e has its square fixed on every row.
    Its two components agree on all rows, so it preserves all contacts on its own. -/
theorem rt_contact (w : rw_marked Q e o f M D P)
    (p : sc_pair Q A B) (ek : A e k) (ke : Q k e) :
    sc_pair Q A A ∧
    (∀ {x u v}, A x u → B x v → SameRow Q u v) ∧
    ∀ {x y z}, A x y → A y z → SameRow Q x z := by
  have g := w.2.2.2.2.2.2.2
  obtain ⟨H,J,i,_,_,h,ei,ik,_,_,_,close,_⟩ :=
    (g.2 k (p.1.aligned ek)).resolve_left (rw_excluded w p ek)
  have root := rw_reflection (Q := Q) (e := e) ⟨o,f,M,D,P,w⟩ _ _ h
  have h2 := sc_double root
  have hit : Chain H H e k := ⟨i,ei,ik⟩
  have back := close ke
  have square {x y z} (xy : A x y) (yz : A y z) : SameRow Q x z := by
    obtain ⟨u,xu⟩ := h2.1.1 x
    obtain ⟨v,uv⟩ := h2.1.1 u
    have same := (rw_faithful w h2 p hit ek (fun _ => Iff.rfl)).1
    have fixed := rw_motion_fixed w.1 (rw_axes g) (rw_outside w) (pmv_of (sc_double h2))
      ⟨k,hit,back⟩ (show Chain (Chain H H) (Chain H H) x v from ⟨u,xu,uv⟩)
    exact fun t => (fixed t).trans (same _ _ _ _ uv yz (same _ _ _ _ xu xy (fun _ => Iff.rfl)) t)
  obtain ⟨v,ev⟩ := p.2.1.1 e
  obtain ⟨u,ku⟩ := p.1.1 k
  have ve := w.1 _ _ ((square ek ku v).mpr ((p.2.2 ku ev).mp ke))
  have kv := rw_touch g (p.1.aligned ek) (p.2.1.aligned ev) ke ve
  have agree {x y z} (xy : A x y) (xz : B x z) : SameRow Q y z :=
    (rw_faithful w p (sc_swap w.1 p) ek ev kv).1 _ _ _ _ xy xz (fun _ => Iff.rfl)
  refine ⟨⟨p.1,p.1,?_⟩,@agree,@square⟩
  intro x y a b xa yb
  obtain ⟨c,yc⟩ := p.2.1.1 y
  exact (p.2.2 xa yc).trans (rw_column w.1 (agree yb yc)).symm

theorem rt_return (w : rw_marked Q e o f M D P)
    (h : pmv_pair Q H J) (ei : H e i) (ik : H i k) (ke : Q k e) :
    sc_pair Q (Chain H H) (Chain H H) ∧
    (∀ {x y z}, H x y → H y z → ∀ {a b}, J x a → J a b → SameRow Q z b) ∧
    ∀ {x y u v z}, H x y → H y u → H u v → H v z → SameRow Q x z := by
  have p := rw_reflection (Q := Q) (e := e) ⟨o,f,M,D,P,w⟩ _ _ h
  obtain ⟨pair,agree,fixed⟩ := rt_contact w (sc_double p) ⟨i,ei,ik⟩ ke
  exact ⟨pair,fun xy yz => fun xa ab => agree ⟨_,xy,yz⟩ ⟨_,xa,ab⟩,
    fun xy yu uv vz => fixed ⟨_,xy,yu⟩ ⟨_,uv,vz⟩⟩


/-- A nonidentity multiplier cannot fix even one nonexceptional row. -/
theorem rt_free (w : rw_marked Q e o f M D P) (p : sc_pair Q A B)
    (ek : A e k) (xy : A x y) (nx : ¬ SameRow Q x o) (fixed : SameRow Q x y) :
    SameRow Q e k := by
  rcases ge_spread w.1 p ek with yes|spread
  · exact yes
  have ax := total_aligned_flip (rw_align (spread _ _ xy fixed))
  obtain ⟨_,_,q,ex⟩ := (ra_axis w ax).resolve_left nx
  exfalso
  apply rw_outside w
  intro a
  obtain ⟨b,ab⟩ := p.1.1 a
  rcases ge_spread w.1 p ab with same|off
  · exact total_aligned_flip (rw_align (spread _ _ ab same))
  exact total_aligned_flip ((q.1.2.2 ex a).mpr
    (total_aligned_flip (rw_align (off _ _ xy fixed))))

theorem rt_loop (w : rw_marked Q e o f M D P) (p : sc_pair Q A B)
    (ek : A e k) (ke : Q k e) (xy : A x y) (nx : ¬ SameRow Q x o) :
    SameRow Q x y ↔ Q e e := by
  refine ⟨fun fixed => (rt_free w p ek xy nx fixed e).mpr ke,?_⟩
  intro loop
  have row := rw_touch w.2.2.2.2.2.2.2 (p.1.aligned ek) (rw_align (.inl rfl)) ke loop
  exact (rw_faithful w (sc_refl Q) p (rfl : e=e) ek (fun t => (row t).symm)).1
    x x x y rfl xy (fun _ => Iff.rfl)

/-- The four-step walk acts on every row. Its square on any
    nonexceptional row detects the polarity at the marked point. -/
theorem rt_cycle (w : rw_marked Q e o f M D P) (ko : M k o) :
    ∃ H J i j, sc_pair Q H J ∧ H e i ∧ H i k ∧ H k j ∧ H j e ∧
      sc_pair Q (Chain H H) (Chain H H) ∧
      (∀ x y z, H x y → H y z → ¬ SameRow Q x o → (SameRow Q x z ↔ Q e e)) ∧
      (∀ x y z a b, H x y → H y z → J x a → J a b → SameRow Q z b) ∧
      ∀ x y u v z, H x y → H y u → H u v → H v z → SameRow Q x z := by
  have zero := ra_origin w
  obtain ⟨ak,ke,_⟩ := rt_incoming w zero ko
  obtain ⟨H,J,i,_,_,h,ei,ik,_,_,_,close,_⟩ :=
    (w.2.2.2.2.2.2.2.2 k ak).resolve_left (fun row => zero e ((row e).mp ke))
  have p := rw_reflection (Q := Q) (e := e) ⟨o,f,M,D,P,w⟩ _ _ h
  obtain ⟨j,kj,je⟩ := close ke
  obtain ⟨pair,agree,fixed⟩ := rt_return w h ei ik ke
  exact ⟨H,J,i,j,p,ei,ik,kj,je,pair,fun _ y _ xy yz =>
    rt_loop w pair ⟨i,ei,ik⟩ ke ⟨y,xy,yz⟩, fun _ _ _ _ _ xy yz xa ab => agree xy yz xa ab,
    fun _ _ _ _ _ xy yu uv vz => fixed xy yu uv vz⟩

/-- Every nonexceptional input has exact period four in the nonloop
    case. This excludes all of the shorter return times individually. -/
theorem rt_exact (w : rw_marked Q e o f M D P) (p : sc_pair Q H J)
    (ei : H e i) (ik : H i k) (ke : Q k e) (off : ¬ Q e e)
    (nx : ¬ SameRow Q x o) (xy : H x y) (yu : H y u) (uv : H u v) (vz : H v z) :
    ¬ SameRow Q x y ∧ ¬ SameRow Q x u ∧ ¬ SameRow Q x v ∧ SameRow Q x z := by
  have no : ¬ SameRow Q x u := fun row =>
    off ((rt_loop w (sc_double p) ⟨i,ei,ik⟩ ke ⟨y,xy,yu⟩ nx).mp row)
  have first : ¬ SameRow Q x y := fun row => no fun t =>
    (row t).trans (rw_pair_congr p xy yu row t)
  have last := (rt_return w (pmv_of p) ei ik ke).2.2 xy yu uv vz
  exact ⟨first,no,fun row => first (fun t =>
    (last t).trans (rw_pair_congr p xy vz row t).symm),last⟩

theorem rt_decide (w : rw_marked Q e o f M D P) : Q e e ∨ ¬ Q e e := by
  obtain ⟨x,ex⟩ := w.2.1.1 e
  rcases (ra_step w).2.2 _ _ ex with hit|⟨t,rt,xt⟩
  · exact .inl hit
  exact .inr (fun hit => ((pmx_contact w.1 (ra_step w) w.2.2.2.1).2 _ _ ex).mp hit t rt xt)

/-- Directly from the row sentence, a common four-step return whose
    simultaneous square and possible collapse are visible in the table. -/
theorem rt_periods (h : Concise.ContactInput.rows Q) :
    ∃ e o H J i k j, Origin Q o ∧ sc_pair Q H J ∧ Q k e ∧
      H e i ∧ H i k ∧ H k j ∧ H j e ∧ sc_pair Q (Chain H H) (Chain H H) ∧
      (∀ x y u v z, H x y → H y u → H u v → H v z → SameRow Q x z) ∧
      ((Q e e ∧ SameRow Q e k ∧ ∀ x y z, H x y → H y z → SameRow Q x z) ∨
      (¬ Q e e ∧ ¬ SameRow Q e k ∧ ¬ SameRow Q i j ∧
        ∀ x y u v z, ¬ SameRow Q x o → H x y → H y u → H u v → H v z →
          ¬ SameRow Q x y ∧ ¬ SameRow Q x u ∧ ¬ SameRow Q x v ∧ SameRow Q x z)) := by
  obtain ⟨e,o,f,M,D,P,w⟩ := rw_literal.mp h
  obtain ⟨k,ko⟩ := w.2.1.2.1 o
  have zero := ra_origin w
  have ke := (rt_incoming w zero ko).2.1
  obtain ⟨H,J,i,j,p,ei,ik,kj,je,both,test,_,all⟩ := rt_cycle w ko
  refine ⟨e,o,H,J,i,k,j,zero,p,ke,ei,ik,kj,je,both,all,?_⟩
  rcases rt_decide w with hit|off
  · have row := (test _ _ _ ei ik (rw_excluded w (sc_refl Q) rfl)).mpr hit
    left
    exact ⟨hit,row,fun x y z xy yz =>
      (rw_faithful w (sc_refl Q) both (rfl : e=e) ⟨i,ei,ik⟩ row).1
        x x x z rfl ⟨y,xy,yz⟩ (fun _ => Iff.rfl)⟩
  right
  exact ⟨off,fun row => off ((row e).mpr ke),
    fun row => off ((test _ _ _ ik kj (rw_excluded w p ei)).mp row),
    fun _ _ _ _ _ nx xy yu uv vz => rt_exact w p ei ik ke off nx xy yu uv vz⟩

#print axioms rt_incoming
#print axioms rt_contact
#print axioms rt_return
#print axioms rt_free
#print axioms rt_loop
#print axioms rt_cycle
#print axioms rt_exact
#print axioms rt_decide
#print axioms rt_periods
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
