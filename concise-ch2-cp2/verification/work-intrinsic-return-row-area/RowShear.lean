import RowShearStep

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

/-- A pivot that is zero on the first axis reduces both sides
    to diagonal pairs. This is the singular case of elimination. -/
theorem rsh_singular (w : rw_marked Q e o f M D P)
    (h : wa Q e f o x y a) (t : rsh_test Q e o A)
    (s : rsh_step Q e o x y y ∨ rsh_step Q e o y x x) : A x y ↔ A a f := by
  have r := rsh_invariant w a
  have d : (A x y ↔ A f f) ∧ SameRow Q a o := by
    rcases s with l|l
    · exact ⟨(rsh_one w t l).trans ⟨t.2.2 y f,t.2.2 f y⟩,
        wa_unique w (r.1 x y y l h) (wa_self w y)⟩
    · exact ⟨(rsh_two w t l).trans ⟨t.2.2 x f,t.2.2 f x⟩,
        wa_unique w (r.2.1 x y x l h) (wa_self w x)⟩
  exact d.1.trans (rsh_one w t (rsh_from_zero w d.2 f)).symm

/-- With no pivot in the second coordinate both vectors are scalar.
    If the first is nonzero, one shear makes the second equal to it. -/
theorem rsh_both_flat (w : rw_marked Q e o f M D P)
    (h : wa Q e f o x y a) (t : rsh_test Q e o A)
    (hx : ap_value Q e o x f o) (hy : ap_value Q e o y f o) : A x y ↔ A a f := by
  apply rsh_singular w h t
  rcases ag_classify w x with z|⟨k,xk⟩
  · exact .inl (rsh_from_zero w ((am_is_zero w).mp z) y)
  have rx := rsh_flat w hx
  obtain ⟨d,rd,dy,_⟩ := ah_subtract w rx (rsh_flat w hy)
  obtain ⟨j,jx⟩ := ap_divide w rx rd (fun r => (am_is_zero w).mpr r k xk)
  exact .inr ⟨j,d,jx,an_swap w dy⟩

/-- The second coordinates have become zero and one. A nonzero first
    vector can now remove the scalar part of the second vector. -/
theorem rsh_lower (w : rw_marked Q e o f M D P)
    (h : wa Q e f o x y a) (t : rsh_test Q e o A)
    (hx : ap_value Q e o x f o) (hy : ap_value Q e o y f e) : A x y ↔ A a f := by
  rcases ag_classify w x with z|⟨k,xk⟩
  · exact rsh_singular w h t (.inl (rsh_from_zero w ((am_is_zero w).mp z) y))
  have rx := rsh_flat w hx
  obtain ⟨c,rc,fc⟩ := rsh_split w hy
  obtain ⟨j,jx⟩ := ap_divide w rx rc (fun r => (am_is_zero w).mpr r k xk)
  have s : rsh_step Q e o f x y := ⟨j,c,jx,fc⟩
  have xf := (rsh_two w (rsh_invariant w a) s).mpr h
  have xa := ap_unique w (ap_scalar w rx) (wa_read w xf)
  exact (rsh_two w t s).symm.trans (rsh_one w t (rsh_alias w f xa))

theorem rsh_unit_pivot (w : rw_marked Q e o f M D P)
    (h : wa Q e f o x y a) (t : rsh_test Q e o A)
    (hy : ap_value Q e o y f e) : A x y ↔ A a f := by
  obtain ⟨u,s,uf⟩ := rsh_set w hy (am_one_live w) x (am_null w)
  exact (rsh_one w t s).trans (rsh_lower w ((rsh_invariant w a).1 x y u s h) t uf hy)

theorem rsh_pivot (w : rw_marked Q e o f M D P)
    (h : wa Q e f o x y a) (t : rsh_test Q e o A)
    (hx : ap_value Q e o x f b) (nz : ¬ SameRow Q b o) : A x y ↔ A a f := by
  obtain ⟨v,s,vf⟩ := rsh_set w hx nz y am_unit
  exact (rsh_two w t s).trans (rsh_unit_pivot w ((rsh_invariant w a).2.1 x y v s h) t vf)

/-- Every allowed test at a pair has exactly its truth value
    at the pair consisting of the oriented area and the second mark. -/
theorem rsh_normal (w : rw_marked Q e o f M D P)
    (h : wa Q e f o x y a) (t : rsh_test Q e o A) : A x y ↔ A a f := by
  obtain ⟨b,xb,_⟩ := ap_total w x f
  rcases ag_classify w b with z|⟨k,bk⟩
  · have hx := ap_compat w xb am_refl am_refl ((am_is_zero w).mp z)
    obtain ⟨c,yc,_⟩ := ap_total w y f
    rcases ag_classify w c with l|⟨k,ck⟩
    · exact rsh_both_flat w h t hx (ap_compat w yc am_refl am_refl ((am_is_zero w).mp l))
    obtain ⟨u,s,uf⟩ := rsh_set w yc (fun r => (am_is_zero w).mpr r k ck) x am_unit
    exact (rsh_one w t s).trans (rsh_pivot w ((rsh_invariant w a).1 x y u s h) t uf (am_one_live w))
  exact rsh_pivot w h t xb (fun r => (am_is_zero w).mpr r k bk)

/-- Equal oriented areas suffice for indistinguishability by every
    shear test, including for dependent pairs. -/
theorem rsh_complete (w : rw_marked Q e o f M D P)
    (h : wa Q e f o x y a) (g : wa Q e f o u v a)
    (t : rsh_test Q e o A) (p : A x y) : A u v :=
  (rsh_normal w g t).mpr ((rsh_normal w h t).mp p)

/-- The test relation has exactly the fibres of oriented area.
    One direction of transport already suffices. -/
theorem rsh_iff (w : rw_marked Q e o f M D P) (x y u v : X) :
    (∀ A, rsh_test Q e o A → A x y → A u v) ↔
      ∃ a, wa Q e f o x y a ∧ wa Q e f o u v a := by
  constructor
  · intro test
    obtain ⟨a,h⟩ := wa_total w x y
    exact ⟨a,h,test _ (rsh_invariant w a) h⟩
  rintro ⟨a,h,g⟩ A t p
  exact rsh_complete w h g t p

#print axioms rsh_singular
#print axioms rsh_both_flat
#print axioms rsh_lower
#print axioms rsh_unit_pivot
#print axioms rsh_pivot
#print axioms rsh_normal
#print axioms rsh_complete
#print axioms rsh_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
