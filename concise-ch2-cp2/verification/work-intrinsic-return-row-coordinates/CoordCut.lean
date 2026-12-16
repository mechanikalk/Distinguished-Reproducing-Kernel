import CoordStep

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

/-- Positive members of the real line whose cube is at most d. -/
def cq_cut (Q : X → X → Prop) (e o d x : X) :=
  ro_positive Q e o x ∧ ∃ a, cq_cube Q e o x a ∧ ¬ ro_less Q e o d a

/-- The quantifiers for upper bounds and leastness include all fixed rows. -/
def cq_upper (Q : X → X → Prop) (e o : X) (S : X → Prop) (s : X) :=
  am_star Q e o s s ∧ ∀ x, S x → ¬ ro_less Q e o s x

def cq_lub (Q : X → X → Prop) (e o : X) (S : X → Prop) (s : X) :=
  cq_upper Q e o S s ∧ ∀ t, cq_upper Q e o S t → ¬ ro_less Q e o t s

theorem cq_names (w : rw_marked Q e o f M D P)
    (h : cq_cut Q e o d x) (r : SameRow Q x y) : cq_cut Q e o d y := by
  obtain ⟨px,a,⟨t,xx,xt⟩,ha⟩ := h
  exact ⟨ro_pos_transfer w px r,a,⟨t,am_move w xx r r am_refl,am_move w xt r am_refl am_refl⟩,ha⟩

theorem cq_decide (w : rw_marked Q e o f M D P) (pd : ro_positive Q e o d)
    (sx : am_star Q e o x x) : cq_cut Q e o d x ∨ ¬ cq_cut Q e o d x := by
  rcases ro_total w am_star_zero sx with eq|lt|gt
  · exact .inr (fun h => h.1.2 (am_rev eq))
  · have px := (ro_pos_iff w).mpr lt
    obtain ⟨a,xa⟩ := cq_eval w px
    rcases ro_total w (ro_self w pd.1) (ro_self w (cq_pos w px xa).1) with r|p|q
    · exact .inl ⟨px,a,xa,fun l => ro_strict w l r⟩
    · exact .inr (fun ⟨_,_,xb,h⟩ => h (ro_lt_rows w p am_refl (cq_agree w xa xb am_refl)))
    exact .inl ⟨px,a,xa,ro_reverse w q⟩
  exact .inr (fun h => ro_reverse w gt ((ro_pos_iff w).mp h.1))

theorem cq_cap (w : rw_marked Q e o f M D P)
    (pd : ro_positive Q e o d) (px : ro_positive Q e o x)
    (xa : cq_cube Q e o x a) (da : ¬ ro_less Q e o a d) :
    cq_upper Q e o (cq_cut Q e o d) x := by
  refine ⟨ro_self w px.1,?_⟩
  rintro y ⟨py,b,yb,h⟩ xy
  have ab := cq_strict w px py xa yb xy
  rcases ro_total w (ro_self w (cq_pos w px xa).1) (ro_self w pd.1) with r|lt|gt
  · exact h (ro_lt_rows w ab r am_refl)
  · exact da lt
  exact h (ro_trans w gt ab)

theorem cq_bounds (w : rw_marked Q e o f M D P) (pd : ro_positive Q e o d) :
    (∃ x, cq_cut Q e o d x) ∧ ∃ s, cq_upper Q e o (cq_cut Q e o d) s := by
  have pe := ro_unit w
  obtain ⟨a,da⟩ := cq_eval w pd
  rcases ro_total w am_star_one (ro_self w pd.1) with r|lt|gt
  · exact ⟨⟨e,pe,e,cq_one,fun h => ro_strict w h (am_rev r)⟩,
      e,cq_cap w pd pe cq_one (fun h => ro_strict w h r)⟩
  · exact ⟨⟨e,pe,e,cq_one,ro_reverse w lt⟩,
      d,cq_cap w pd pd da (ro_reverse w ((cq_grow w pd da).1 lt))⟩
  exact ⟨⟨d,pd,a,da,ro_reverse w ((cq_grow w pd da).2 gt)⟩,
    e,cq_cap w pd pe cq_one (ro_reverse w gt)⟩

theorem cq_cap_pos (w : rw_marked Q e o f M D P) (pd : ro_positive Q e o d)
    (h : cq_upper Q e o (cq_cut Q e o d) s) : ro_positive Q e o s := by
  obtain ⟨x,hx⟩ := (cq_bounds w pd).1
  rcases ro_total w (ro_self w hx.1.1) h.1 with r|lt|gt
  · exact ro_pos_transfer w hx.1 r
  · exact (ro_pos_iff w).mpr (ro_trans w ((ro_pos_iff w).mp hx.1) lt)
  exact False.elim (h.2 _ hx gt)

/-- In particular a least upper bound is attained. There is no
    intermediate value theorem or completeness principle in the proof. -/
theorem cq_lub_iff (w : rw_marked Q e o f M D P) (pd : ro_positive Q e o d) :
    cq_lub Q e o (cq_cut Q e o d) x ↔ ro_positive Q e o x ∧ cq_cube Q e o x d := by
  constructor
  · rintro ⟨cap,least⟩
    have px := cq_cap_pos w pd cap
    obtain ⟨a,xa⟩ := cq_eval w px
    obtain ⟨y,b,py,yb,up,down⟩ := cq_step w pd px xa
    rcases ro_total w (ro_self w (cq_pos w px xa).1) (ro_self w pd.1) with r|lt|gt
    · obtain ⟨t,xx,xt⟩ := xa
      exact ⟨px,t,xx,am_move w xt am_refl am_refl r⟩
    · obtain ⟨xy,bd⟩ := up lt
      exact False.elim (cap.2 y ⟨py,b,yb,ro_reverse w bd⟩ xy)
    obtain ⟨yx,db⟩ := down gt
    exact False.elim (least y (cq_cap w pd py yb (ro_reverse w db)) yx)
  rintro ⟨px,h⟩
  have irr : ¬ ro_less Q e o d d := fun l => ro_strict w l am_refl
  exact ⟨cq_cap w pd px h irr,fun _ u => u.2 x ⟨px,d,h,irr⟩⟩

#print axioms cq_cut
#print axioms cq_upper
#print axioms cq_lub
#print axioms cq_names
#print axioms cq_decide
#print axioms cq_cap
#print axioms cq_bounds
#print axioms cq_cap_pos
#print axioms cq_lub_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
