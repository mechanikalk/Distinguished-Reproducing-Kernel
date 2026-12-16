import ReturnBasisWalk
import ReturnBasisShift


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

local notation "RBPt" => (Bool × Bool)

/-- Every row meets three points. The missing point has its first bit flipped. -/
def rb_null_edge (x y : RBPt) := x.1 = y.1 ∨ x.2 ≠ y.2

theorem rb_null_ne (b : Bool) : b ≠ !b := by
  cases b <;> intro h <;> nomatch h

theorem rb_null_radial {x y : RBPt} (r : Radial rb_null_edge x y) : x=y :=
  r.resolve_right (fun h => h ⟨(x.1,!y.2),.inl rfl,.inr (rb_null_ne y.2)⟩)

theorem rb_null_quiet (x y : RBPt) : sx_quiet rb_null_edge x y ↔ y=(!x.1,x.2) := by
  constructor
  · intro h
    have neq : y.1 ≠ x.1 := fun m => h x (.inl rfl) (.inl m)
    have eq : ¬ y.2 ≠ x.2 := fun n => h x (.inl rfl) (.inr n)
    apply Prod.ext
    · change y.1 = !x.1
      cases a : y.1 <;> cases b : x.1
      · exact (neq (a.trans b.symm)).elim
      · rfl
      · rfl
      exact (neq (a.trans b.symm)).elim
    change y.2 = x.2
    cases a : y.2 <;> cases b : x.2
    · rfl
    · exact (eq (fun e => Bool.noConfusion (a.symm.trans (e.trans b)))).elim
    · exact (eq (fun e => Bool.noConfusion (a.symm.trans (e.trans b)))).elim
    rfl
  rintro rfl t rt
  obtain rfl := rb_null_radial rt
  exact fun h => h.elim (fun e => rb_null_ne _ e.symm) (fun n => n rfl)

theorem rb_null_two (x y : RBPt) : sx_next rb_null_edge (sx_quiet rb_null_edge x) y ↔ x=y := by
  constructor
  · rintro ⟨v,_,xv,vy⟩
    obtain rfl := (rb_null_quiet x v).mp xv
    obtain rfl := (rb_null_quiet _ y).mp vy
    cases x with
    | mk b c => cases b <;> rfl
  rintro rfl
  refine ⟨(!x.1,x.2),fun z => z _ (.inl rfl),(rb_null_quiet _ _).mpr rfl,
    (rb_null_quiet _ _).mpr ?_⟩
  cases x with
  | mk b c => cases b <;> rfl

theorem rb_null_aligned {x y : RBPt} (h : Aligned rb_null_edge x y) : x=y := by
  obtain ⟨a,r,row⟩ := h
  obtain rfl := rb_null_radial r
  have eq : x=(!(!x.1),x.2) := by
    cases x with
    | mk b c => cases b <;> rfl
  have off := (rb_null_quiet (!x.1,x.2) x).mpr eq
  exact eq.trans ((rb_null_quiet _ _).mp (fun t rt yt => off t rt ((row t).mpr yt))).symm

theorem rb_null_hit {H J : RBPt → RBPt → Prop}
    (m : sc_pair rb_null_edge H J) (x y : RBPt) :
    ProbeHit rb_null_edge H x y ↔ rb_null_edge x y := by
  have pin {t} (yt : H y t) : y=t :=
    rb_null_aligned ((m.1.2.2 yt y).mp ⟨y,.inl rfl,fun _ => Iff.rfl⟩)
  constructor
  · rintro ⟨t,yt,xt⟩
    exact (pin yt).symm ▸ xt
  intro xy
  obtain ⟨t,yt⟩ := m.1.1 y
  exact ⟨t,yt,pin yt ▸ xy⟩

theorem rb_null_turn (x : RBPt) :
    let e : RBPt := (false,false)
    ∃ y D, sc_turn rb_null_edge D ∧ D x y ∧ Aligned rb_null_edge e y ∧
      ∃ u, D u e ∧ ((∃ a, Radial rb_null_edge e a ∧ rb_null_edge u a) ∨ sx_quiet rb_null_edge e u) := by
  intro e
  let g := fun u : RBPt => (Bool.xor x.1 u.1,Bool.xor x.2 u.2)
  have toggle (p q : Bool) : Bool.xor p (Bool.xor p q)=q := by cases p <;> cases q <;> rfl
  have rev (u : RBPt) : g (g u) = u := Prod.ext (toggle _ _) (toggle _ _)
  have zero (p : Bool) : Bool.xor p p=false := by cases p <;> rfl
  have gx : g x=e := Prod.ext (zero _) (zero _)
  have bit (p u v : Bool) : u=v ↔ Bool.xor p u=Bool.xor p v :=
    ⟨fun eq => congrArg _ eq,fun eq =>
      (toggle p u).symm.trans ((congrArg (Bool.xor p) eq).trans (toggle p v))⟩
  have on (u v : RBPt) : rb_null_edge u v ↔ rb_null_edge (g u) (g v) :=
    or_congr (bit _ _ _) (not_congr (bit _ _ _))
  have turn : sc_turn rb_null_edge (fun u v => g u=v) := by
    refine ⟨fun u => ⟨g u,rfl⟩,fun v => ⟨g v,rev v⟩,?_⟩
    rintro u v _ _ rfl rfl H J m
    exact (rb_null_hit m u v).trans ((on _ _).trans (rb_null_hit m _ _).symm)
  refine ⟨e,_,turn,gx,⟨_,.inl rfl,fun _ => Iff.rfl⟩,x,gx,?_⟩
  cases x with
  | mk p q =>
    cases p
    · exact .inl ⟨e,.inl rfl,.inl rfl⟩
    cases q
    · exact .inr ((rb_null_quiet _ _).mpr rfl)
    exact .inl ⟨e,.inl rfl,.inr (fun h => Bool.noConfusion h)⟩

theorem rb_null_parallel (Q : X → X → Prop) : Generation.Parallel Q Eq := by
  refine ⟨fun x => ⟨x,rfl⟩,fun x => ⟨x,rfl⟩,?_⟩
  rintro k x y u v _ rfl rfl
  exact Iff.rfl


theorem rb_null_shift (h : Q e e) : rb_shift Q e e :=
  ⟨_,e,rb_null_parallel Q,rfl,h,rfl,fun _ _ ⟨x,xt⟩ => ⟨x,x,rfl,xt,xt⟩⟩

/-- With the contact disjunction, a four-point graph has a genuine
    two-step angular return and a simultaneous walk but no origin. -/
theorem rb_null_contact :
    let A := rb_null_edge
    let e : RBPt := (false,false)
    (∀ x y, A x y → A y x) ∧ rb_shift A e e ∧ rb_local A e e ∧ sc_cycle A e e ∧
    (∀ x, ∃ y D, sc_turn A D ∧ D x y ∧ Aligned A e y ∧
      ∃ u, D u e ∧ ((∃ a, Radial A e a ∧ A u a) ∨ sx_quiet A e u)) ∧
    (∀ z, ¬ Origin A z) ∧ ¬ ir_datum A := by
  intro A e
  have zero : ∀ z, ¬ Origin A z := fun z h => h z (.inl rfl)
  refine ⟨fun _ _ h => h.imp Eq.symm Ne.symm,rb_null_shift (.inl rfl),?_,?_,
    rb_null_turn,zero,fun ⟨_,z,g,_⟩ => zero z g.2.1⟩
  · intro a b ra rb
    obtain rfl := rb_null_radial ra
    obtain rfl := rb_null_radial rb
    exact .inr (.inr ⟨Eq,Eq,Eq,Eq,sx_next A (sx_quiet A e),e,sc_refl A,sc_refl A,rfl,rfl,
      fun _ init step => step _ _ _ _ _ (init _ _ rfl rfl) rfl rfl,
      (rb_null_two _ _).mpr rfl,fun _ h => .inl ((rb_null_two _ _).mp h)⟩)
  exact ⟨_,_,sc_twice A e,(rb_null_two _ _).mpr rfl,fun _ h =>
    ⟨_,.inl ((rb_null_two _ _).mp h),fun _ => Iff.rfl⟩,
    fun _ ra => .inl (rb_null_radial ra).symm⟩

/-- The stronger address version still allows the coincident marks
    if the origin test is simply removed. Every row is full and
    the first disjunct of the local test then always applies. -/
theorem rb_null_address :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X),
      (∀ x y, Q x y → Q y x) ∧ rb_shift Q e o ∧ rb_local Q e o ∧
      (∀ x, ∃ y D, sc_turn Q D ∧ D x y ∧ Aligned Q e y ∧
        ∃ u a, D u e ∧ Radial Q e a ∧ Same Q e u a) ∧
      sc_shift Q e o ∧ e=o ∧ (∀ x y, Q x y) ∧ (∀ z, ¬ Origin Q z) ∧ ¬ ir_datum Q := by
  let A := fun (_ _ : Bool) => True
  have zero : ∀ z, ¬ Origin A z := fun z h => h z True.intro
  have hit {T J : Bool → Bool → Prop} (pair : sc_pair A T J) (x y : Bool) :
      ProbeHit A T x y := by
    obtain ⟨a,ya⟩ := pair.1.1 y
    exact ⟨a,ya,True.intro⟩
  have turn : sc_turn A A :=
    ⟨fun x => ⟨x,True.intro⟩,fun y => ⟨y,True.intro⟩,
      fun _ _ _ _ p => ⟨fun _ => hit p _ _,fun _ => hit p _ _⟩⟩
  have motion : Generation.Parallel A A :=
    ⟨turn.1,turn.2.1,fun _ _ _ =>
      ⟨fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩⟩
  refine ⟨Bool,A,false,false,fun _ _ _ => True.intro,rb_null_shift True.intro,?_,?_,
    ⟨A,false,motion,True.intro,True.intro,True.intro,
      fun x => ⟨A,x,motion,True.intro,True.intro,True.intro⟩⟩,rfl,(fun _ _ => True.intro),zero,
    fun ⟨_,z,g,_⟩ => zero z g.2.1⟩
  · intro a _ ra _
    exact .inl (ra.resolve_right (fun h => h ⟨a,True.intro,True.intro⟩)).symm
  intro x
  exact ⟨false,A,turn,True.intro,⟨false,.inl rfl,fun _ => Iff.rfl⟩,
    false,false,True.intro,.inl rfl,fun _ _ => Iff.rfl⟩

#print axioms rb_null_edge
#print axioms rb_null_ne
#print axioms rb_null_radial
#print axioms rb_null_quiet
#print axioms rb_null_two
#print axioms rb_null_aligned
#print axioms rb_null_hit
#print axioms rb_null_turn
#print axioms rb_null_parallel
#print axioms rb_null_shift
#print axioms rb_null_contact
#print axioms rb_null_address
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
