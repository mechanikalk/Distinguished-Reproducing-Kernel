import TransportResults
import TransportRoot
import TransportGrowth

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

open Concise.ContactInput

/-- The equation is read directly from the compact table at the unit. -/
def ty_twice (Q : X → X → Prop) (e : X) (K : X → X → X → Prop) :=
  ∃ x d, shiftBy Q e e d ∧ K x e d

theorem ty_visible (w : rw_marked Q e o f M D P)
    (p : Concise.ContactInput.readings Q e K L) :
    ty_twice Q e K ↔ tx_root Q e o := by
  have k := ((tl_formula w).mp p).1
  constructor
  · rintro ⟨x,d,s,t⟩
    obtain ⟨a,_,r,b,_,rr,rb⟩ := (k x e d).mp t
    exact ⟨d,r,b,(tl_add w).mp s,rr,rb⟩
  rintro ⟨d,r,b,ee,rr,rb⟩
  obtain ⟨x,ax,xe,_⟩ := ah_subtract w (ad_axis w rr) am_unit
  exact ⟨x,d,(tl_add w).mpr ee,(k x e d).mpr ⟨x,ap_scalar w ax,r,b,an_swap w xe,rr,rb⟩⟩

/-- An arithmetic correspondence on the scalar rows. There is no
    surjectivity requirement and there is no designated imaginary unit. -/
def ty_map (Q : X → X → Prop) (e o : X) (R : Y → Y → Prop) (E O : Y) (F : X → Y → Prop) :=
  F e E ∧ (∀ x, Aligned Q e x → ∃ y, F x y) ∧
  (∀ a b c i j k, F a i → F b j → F c k → IntrinsicSum Q a b c → IntrinsicSum R i j k) ∧
  ∀ a b c i j k, F a i → F b j → F c k → am_mul Q e o a b c → am_mul R E O i j k

theorem ty_send (w : rw_marked Q e o f M D P) (g : ty_map Q e o R E O F)
    (t : tx_root Q e o) : tx_root R E O := by
  obtain ⟨d,r,b,ee,rr,rb⟩ := t
  obtain ⟨i,di⟩ := g.2.1 d (an_sum_axis w am_unit am_unit ee)
  obtain ⟨j,rj⟩ := g.2.1 r (ad_axis w rr)
  obtain ⟨k,bk⟩ := g.2.1 b (am_closed w rr (ad_axis w rr))
  exact ⟨i,j,k,g.2.2.1 _ _ _ _ _ _ g.1 g.1 di ee,
    g.2.2.2 _ _ _ _ _ _ rj rj bk rr,g.2.2.2 _ _ _ _ _ _ rj bk di rb⟩

/-- Algebraic complex structure, exact transport and both readings
    on one set of marks. This is a conclusion about each example. -/
def ty_common (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) :=
  rows Q ∧ rax_solution Q e K L ∧
  Concise.ContactInput.readings Q e K L ∧
  Concise.ContactInput.readings (tl_missing (translateAll Q)) e K L ∧
  ta_cocycle Q e o K ∧ ta_cocycle Q e o (ta_reverse Q o L) ∧
  (ty_twice Q e K ↔ tx_root Q e o) ∧
  (∀ x, Aligned Q e x → ∃ y, Aligned Q e y ∧ am_mul Q e o y y x) ∧
  ∃ n i j, IntrinsicSum Q e n o ∧ am_mul Q e o i i n ∧ am_star Q e o i j ∧
    IntrinsicSum Q i j o ∧ ¬ SameRow Q i j ∧
    ∀ x, Aligned Q e x →
      ∃ u v t, am_star Q e o u u ∧ am_star Q e o v v ∧ am_mul Q e o i v t ∧
        IntrinsicSum Q u t x ∧
        ∀ p q r, am_star Q e o p p → am_star Q e o q q → am_mul Q e o i q r →
          IntrinsicSum Q p r x → SameRow Q p u ∧ SameRow Q q v

theorem ty_build (w : rw_marked Q e o f M D P) :
    ty_common Q e o (ac_compact Q e o) (ac_partner Q e o) := by
  have h := rw_literal.mpr (show ∃ a, rw_at Q a from ⟨e,o,f,M,D,P,w⟩)
  obtain ⟨n,en,_⟩ := (an_group w).inverse e
  obtain ⟨i,j,_,_,ii,_,_,_,ne,ij,opp,_⟩ := an_quarter w en
  exact ⟨h,rax_solution_iff.mpr (au_build w),tl_pair w,tl_again w (tl_decode h) (tl_pair w),
    (ta_both w).1,(ta_both w).2,ty_visible w (tl_pair w),fun _ => rr_root w,
    n,i,j,en,ii,ij,opp,ne,fun _ => ri_parts w en ii⟩

theorem ty_from_rows (h : rows Q) : ∃ e o K L, ty_common Q e o K L := by
  obtain ⟨_,_,_,_,_,_,w⟩ := rw_literal.mp h
  exact ⟨_,_,_,_,ty_build w⟩

#print axioms ty_twice
#print axioms ty_visible
#print axioms ty_map
#print axioms ty_send
#print axioms ty_common
#print axioms ty_build
#print axioms ty_from_rows
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
