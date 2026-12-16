import ReturnArithmeticOrigin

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
theorem am_refl : SameRow Q x x := fun _ => Iff.rfl

theorem am_rev (r : SameRow Q x y) : SameRow Q y x := fun t => (r t).symm

theorem am_trans (r : SameRow Q x y) (s : SameRow Q y z) : SameRow Q x z :=
  fun t => (r t).trans (s t)

theorem am_along (r : Aligned Q e x) (s : SameRow Q x y) : Aligned Q e y := by
  obtain ⟨u,ru,h⟩ := r
  exact ⟨u,ru,am_trans h s⟩

theorem am_unit : Aligned Q e e := rw_align (.inl rfl)

theorem am_exact (w : rw_marked Q e o f M D P) (p : pmv_pair Q H J) : sc_pair Q H J :=
  rw_reflection (Q := Q) (e := e) ⟨o,f,M,D,P,w⟩ _ _ p

theorem am_one_live (w : rw_marked Q e o f M D P) : ¬ SameRow Q e o :=
  rw_excluded w (sc_refl Q) rfl

theorem am_full (p : sc_pair Q H J) :
    ∃ A, sc_pair Q A J ∧ ∀ a b x y, H a b → SameRow Q a x → SameRow Q b y → A x y := by
  obtain ⟨B,m,s⟩ := ge_saturate p
  obtain ⟨C,n,t⟩ := ge_saturate (rb_shift_back m)
  exact ⟨_,rb_shift_back n,fun a b x y h u v => t y a x (s a b y h v) u⟩

theorem am_both (w : rw_marked Q e o f M D P)
    (p : sc_pair Q A B) (q : sc_pair Q H J) (ea : A e a) (eb : H e b)
    (ab : SameRow Q a b) :
    (∀ x y u v, A x u → H y v → (SameRow Q x y ↔ SameRow Q u v)) ∧
    (∀ x y u v, B x u → J y v → (SameRow Q x y ↔ SameRow Q u v)) := by
  have r := rw_faithful w p q ea eb ab
  constructor
  · intro x y u v xu yv
    refine ⟨r.1 _ _ _ _ xu yv,?_⟩
    intro h
    obtain ⟨t,yt⟩ := p.1.1 y
    exact (ge_rows p xu yt).mpr (am_trans h (am_rev (r.1 _ _ _ _ yt yv am_refl)))
  intro x y u v xu yv
  obtain ⟨t,tv⟩ := p.2.1.2.1 v
  have ty := r.2 _ _ _ tv yv
  exact ⟨fun xy => (ge_rows (sc_swap w.1 p) xu tv).mp (am_trans xy (am_rev ty)),
    fun uv => am_trans ((ge_rows (sc_swap w.1 p) xu tv).mpr uv) ty⟩

/-- Move the unit to the first argument and apply that action to x. -/
def am_mul (Q : X → X → Prop) (e o a x y : X) :=
  (SameRow Q a o ∧ SameRow Q y o) ∨ ∃ H J, pmv_pair Q H J ∧ H e a ∧ H x y

theorem am_of (p : sc_pair Q H J) (ea : H e a) (xy : H x y) : am_mul Q e o a x y :=
  .inr ⟨_,_,pmv_of p,ea,xy⟩

theorem am_congr (w : rw_marked Q e o f M D P) (m : am_mul Q e o a x u)
    (n : am_mul Q e o b y v) (ab : SameRow Q a b) (xy : SameRow Q x y) :
    SameRow Q u v := by
  rcases m with ⟨ao,uo⟩|⟨A,B,p,ea,xu⟩ <;> rcases n with ⟨bo,vo⟩|⟨H,J,q,eb,yv⟩
  · exact am_trans uo (am_rev vo)
  · exact (rw_excluded w (am_exact w q) eb (am_trans (am_rev ab) ao)).elim
  · exact (rw_excluded w (am_exact w p) ea (am_trans ab bo)).elim
  exact (rw_faithful w (am_exact w p) (am_exact w q) ea eb ab).1 _ _ _ _ xu yv xy

theorem am_move (w : rw_marked Q e o f M D P) (m : am_mul Q e o a x u)
    (ab : SameRow Q a b) (xy : SameRow Q x y) (uv : SameRow Q u v) :
    am_mul Q e o b y v := by
  rcases m with ⟨ao,uo⟩|⟨A,B,p,ea,xu⟩
  · exact .inl ⟨am_trans (am_rev ab) ao,am_trans (am_rev uv) uo⟩
  obtain ⟨H,h,s⟩ := am_full (am_exact w p)
  exact am_of h (s _ _ _ _ ea am_refl ab) (s _ _ _ _ xu xy uv)

theorem am_one_left : am_mul Q e o e x x := am_of (sc_refl Q) rfl rfl

theorem am_one_right (w : rw_marked Q e o f M D P) (ax : Aligned Q e a) :
    am_mul Q e o a e a := by
  rcases ra_axis w ax with z|⟨H,J,p,ea⟩
  · exact .inl ⟨z,z⟩
  exact am_of p ea ea

theorem am_zero_left : am_mul Q e o o x o := .inl ⟨am_refl,am_refl⟩

theorem am_total (w : rw_marked Q e o f M D P) (ra : Aligned Q e a) (x : X) :
    ∃ u, am_mul Q e o a x u ∧ ∀ v, am_mul Q e o a x v → SameRow Q v u := by
  suffices ∃ u, am_mul Q e o a x u by
    obtain ⟨u,m⟩ := this
    exact ⟨u,m,fun _ n => am_congr w n m am_refl am_refl⟩
  rcases ra_axis w ra with z|⟨H,J,p,ea⟩
  · exact ⟨o,.inl ⟨z,am_refl⟩⟩
  obtain ⟨u,xu⟩ := p.1.1 x
  exact ⟨u,am_of p ea xu⟩

#print axioms am_refl
#print axioms am_rev
#print axioms am_trans
#print axioms am_along
#print axioms am_unit
#print axioms am_exact
#print axioms am_one_live
#print axioms am_full
#print axioms am_both
#print axioms am_mul
#print axioms am_of
#print axioms am_congr
#print axioms am_move
#print axioms am_one_left
#print axioms am_one_right
#print axioms am_zero_left
#print axioms am_total
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
