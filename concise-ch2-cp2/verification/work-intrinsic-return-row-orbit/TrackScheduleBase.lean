import TrackMarksHistory
import TrackMotionCells
import TrackOrbit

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

variable {p q r s n g : X}

/-- Equality of arbitrary rows can be tested by the zero row of a difference. -/
theorem trs_decide (w : rw_marked Q e o f M D P) (x y : X) :
    SameRow Q x y ∨ ¬ SameRow Q x y := by
  obtain ⟨b,xb⟩ := (an_group w).reversible.onto x y
  have xo := ((an_group w).reversible.zero (ra_origin w) x).2
  rcases ro_cases w b with bo|nb
  · exact .inl ((an_group w).single xo ((ag_rows w am_refl bo am_refl).mp xb))
  exact .inr (fun r => nb ((an_group w).cancel xb xo (am_rev r)))


/-- The six labels of an orbit transition and its opposite unit-column readings. -/
def trs_cells (Q : X → X → Prop) (e o d : X) (K L : X → X → X → Prop) (x y t u a b : X) :=
  trq_move Q e o d x y ∧ IntrinsicSum Q e t y ∧ IntrinsicSum Q u t o ∧ K t e a ∧ L u e b

/-- All six positions separate samples with strictly ordered starting rows.
    No injectivity of cubing on the full scalar field is required. -/
theorem trs_distinct (w : rw_marked Q e o f M D P) (read : Concise.ContactInput.readings Q e K L)
    (ee : IntrinsicSum Q e e d) {x' y' t' u' a' b' : X}
    (h : trs_cells Q e o d K L x y t u a b) (h' : trs_cells Q e o d K L x' y' t' u' a' b')
    (lt : ro_less Q e o x x') :
    ¬ SameRow Q x x' ∧ ¬ SameRow Q y y' ∧ ¬ SameRow Q t t' ∧
      ¬ SameRow Q u u' ∧ ¬ SameRow Q a a' ∧ ¬ SameRow Q b b' := by
  obtain ⟨xy,et,ut,v⟩ := h
  obtain ⟨xy',et',ut',v'⟩ := h'
  have yy := (trm_order w (trq_two w ee) xy xy').mp lt
  have tt := ro_strict w ((ro_translate w et et').mpr yy)
  have uu : ¬ SameRow Q u u' := fun r => tt ((an_group w).cancel
    ((ag_rows w r am_refl am_refl).mp ut) ut' am_refl)
  obtain ⟨ya,ab⟩ := (trm_at w read xy.2.1 et ut).mp v
  obtain ⟨ya',ab'⟩ := (trm_at w read xy'.2.1 et' ut').mp v'
  have aa := ro_strict w (cq_strict w xy.2.1 xy'.2.1 ya ya' yy)
  have pb := trm_inv_pos w (cq_pos w xy.2.1 ya) ab
  have rb := cq_axis w pb
  refine ⟨ro_strict w lt,ro_strict w yy,tt,uu,aa,?_⟩
  intro bb
  have other := am_move w ab' am_refl (am_rev bb) am_refl
  exact aa ((am_cancel w pb.2 (ah_reverse w rb ab) (ah_reverse w rb other)).mpr am_refl)

/-- A family of transitions exists arbitrarily far along the orbit. -/
def trs_supply (Q : X → X → Prop) (e o d : X) (K L : X → X → X → Prop)
    (T : X → X → X → X → X → X → Prop) :=
  ∀ r, trq_orbit Q e o d r → ∃ x y t u a b, trq_orbit Q e o d x ∧ ro_less Q e o r x ∧
    trs_cells Q e o d K L x y t u a b ∧ T x y t u a b

theorem trs_initial (w : rw_marked Q e o f M D P) (read : Concise.ContactInput.readings Q e K L)
    (ee : IntrinsicSum Q e e d) : trs_supply Q e o d K L (fun _ _ _ _ _ _ => True) := by
  intro r hr
  obtain ⟨x,rx⟩ := trm_next w (trq_two w ee) (trq_grow w ee hr).1
  obtain ⟨y,xy⟩ := trm_next w (trq_two w ee) rx.2.1
  obtain ⟨a,b,t,u,et,ut,out⟩ := trm_cell_total w read xy.2.1
  exact ⟨x,y,t,u,a,b,trq_push hr rx,(trq_grow w ee hr).2.2 _ rx,⟨xy,et,ut,out⟩,True.intro⟩

/-- Keep the previous tests and avoid a finite batch in one further position.
    If the first candidate collides, a strictly later candidate cannot collide. -/
theorem trs_avoid (w : rw_marked Q e o f M D P) (batch : Batch S)
    {T : X → X → X → X → X → X → Prop} (h : trs_supply Q e o d K L T)
    (pick : X → X → X → X → X → X → X)
    (diff : ∀ {x y t u a b x' y' t' u' a' b'}, trs_cells Q e o d K L x y t u a b →
      trs_cells Q e o d K L x' y' t' u' a' b' → ro_less Q e o x x' →
        ¬ SameRow Q (pick x y t u a b) (pick x' y' t' u' a' b')) :
    trs_supply Q e o d K L (fun x y t u a b =>
      (∀ z, S z → ¬ SameRow Q (pick x y t u a b) z) ∧ T x y t u a b) := by
  let keep := fun V : X → Prop => trs_supply Q e o d K L (fun x y t u a b =>
    (∀ z, V z → ¬ SameRow Q (pick x y t u a b) z) ∧ T x y t u a b)
  obtain ⟨V,fin,eq⟩ := batch
  have ok : keep V := by
    apply fin keep
    · intro r hr
      obtain ⟨x,y,t,u,a,b,hx,lt,c,v⟩ := h r hr
      exact ⟨x,y,t,u,a,b,hx,lt,c,(fun _ f => f.elim),v⟩
    intro U z ih r hr
    obtain ⟨x,y,t,u,a,b,hx,lt,c,free,v⟩ := ih r hr
    rcases trs_decide w (pick x y t u a b) z with row|ne
    · obtain ⟨i,j,k,l,m,n,hi,gt,c',late,v'⟩ := ih x hx
      refine ⟨i,j,k,l,m,n,hi,ro_trans w lt gt,c',?_,v'⟩
      rintro q (old|rfl)
      · exact late _ old
      exact fun s => diff c c' gt (am_trans row (am_rev s))
    refine ⟨x,y,t,u,a,b,hx,lt,c,?_,v⟩
    rintro q (old|rfl)
    · exact free _ old
    exact ne
  intro r hr
  obtain ⟨x,y,t,u,a,b,hx,lt,c,free,v⟩ := ok r hr
  exact ⟨x,y,t,u,a,b,hx,lt,c,(fun z old => free z ((eq z).mp old)),v⟩

#print axioms trs_decide
#print axioms trs_cells
#print axioms trs_distinct
#print axioms trs_supply
#print axioms trs_initial
#print axioms trs_avoid
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
