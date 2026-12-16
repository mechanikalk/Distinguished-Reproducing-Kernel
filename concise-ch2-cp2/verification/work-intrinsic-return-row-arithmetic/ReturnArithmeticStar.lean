import ReturnArithmeticProduct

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
/-- The adjoint reads the inverse partner of the multiplier.
    The zero row is its own adjoint. -/
def am_star (Q : X → X → Prop) (e o a b : X) :=
  (SameRow Q a o ∧ SameRow Q b o) ∨ ∃ H J, pmv_pair Q H J ∧ H e a ∧ J b e

theorem am_star_one : am_star Q e o e e :=
  .inr ⟨_,_,pmv_of (sc_refl Q),rfl,rfl⟩

theorem am_star_zero : am_star Q e o o o := .inl ⟨am_refl,am_refl⟩

theorem am_star_rev (w : rw_marked Q e o f M D P) (s : am_star Q e o a b) :
    am_star Q e o b a := by
  rcases s with ⟨ao,bo⟩|⟨H,J,p,ea,be⟩
  · exact .inl ⟨bo,ao⟩
  exact .inr ⟨_,_,pmv_of (rb_shift_back (sc_swap w.1 (am_exact w p))),be,ea⟩

theorem am_star_axis (w : rw_marked Q e o f M D P) (s : am_star Q e o a b) :
    Aligned Q e a := by
  rcases s with ⟨ao,_⟩|⟨_,_,p,ea,_⟩
  · exact am_along (am_null w) (am_rev ao)
  exact p.1.aligned ea

theorem am_star_congr (w : rw_marked Q e o f M D P) (s : am_star Q e o a x)
    (t : am_star Q e o b y) (ab : SameRow Q a b) : SameRow Q x y := by
  rcases s with ⟨ao,xo⟩|⟨A,B,p,ea,xe⟩ <;> rcases t with ⟨bo,yo⟩|⟨H,J,q,eb,ye⟩
  · exact am_trans xo (am_rev yo)
  · exact (rw_excluded w (am_exact w q) eb (am_trans (am_rev ab) ao)).elim
  · exact (rw_excluded w (am_exact w p) ea (am_trans ab bo)).elim
  exact (rw_faithful w (am_exact w p) (am_exact w q) ea eb ab).2 _ _ _ xe ye

theorem am_star_total (w : rw_marked Q e o f M D P) (ax : Aligned Q e a) :
    ∃ b, Aligned Q e b ∧ am_star Q e o a b ∧ am_star Q e o b a ∧
      ∀ c, am_star Q e o a c → SameRow Q c b := by
  suffices ∃ b, am_star Q e o a b by
    obtain ⟨b,s⟩ := this
    have r := am_star_rev w s
    exact ⟨b,am_star_axis w r,s,r,fun _ h => am_star_congr w h s am_refl⟩
  rcases ra_axis w ax with ao|⟨H,J,p,ea⟩
  · exact ⟨o,.inl ⟨ao,am_refl⟩⟩
  obtain ⟨b,be⟩ := p.2.1.2.1 e
  exact ⟨b,.inr ⟨H,J,pmv_of p,ea,be⟩⟩

theorem am_star_move (w : rw_marked Q e o f M D P) (s : am_star Q e o a b)
    (ax : SameRow Q a x) (by' : SameRow Q b y) : am_star Q e o x y := by
  rcases s with ⟨ao,bo⟩|⟨A,B,p,ea,be⟩
  · exact .inl ⟨am_trans (am_rev ax) ao,am_trans (am_rev by') bo⟩
  obtain ⟨H,h,u⟩ := am_full (am_exact w p)
  obtain ⟨J,j,v⟩ := am_full (sc_swap w.1 h)
  exact .inr ⟨H,J,pmv_of (sc_swap w.1 j),u _ _ _ _ ea am_refl ax,v _ _ _ _ be by' am_refl⟩

/-- The adjoint can be moved to the other side of every comparison. -/
theorem am_adjoint (w : rw_marked Q e o f M D P) (s : am_star Q e o a b)
    (ax : am_mul Q e o a x u) (by' : am_mul Q e o b y v) : Q u y ↔ Q x v := by
  rcases s with ⟨ao,bo⟩|⟨A,B,p,ea,be⟩
  · have zu := (am_is_zero w).mpr ((am_zero w ax).mpr (.inl ao))
    have zv := (am_is_zero w).mpr ((am_zero w by').mpr (.inl bo))
    exact ⟨fun h => (zu _ h).elim,fun h => (zv _ (w.1 _ _ h)).elim⟩
  have h := am_exact w p
  obtain ⟨r,xr⟩ := h.1.1 x
  obtain ⟨t,ty⟩ := h.2.1.2.1 y
  have ur := am_congr w ax (am_of h ea xr) am_refl am_refl
  have vt := am_congr w by' (am_of (rb_shift_back (sc_swap w.1 h)) be ty) am_refl am_refl
  exact (ur y).trans ((h.2.2 xr ty).symm.trans (rw_column w.1 vt).symm)

theorem am_character (w : rw_marked Q e o f M D P) (ra : Aligned Q e a) :
    am_star Q e o a b ↔ ∀ x u, am_mul Q e o a x u → (Q u e ↔ Q x b) := by
  constructor
  · exact fun s _ _ m => am_adjoint w s m (am_one_right w (am_star_axis w (am_star_rev w s)))
  intro test
  obtain ⟨c,rc,s,_⟩ := am_star_total w ra
  apply am_star_move w s am_refl
  intro x
  obtain ⟨u,m,_⟩ := am_total w ra x
  have cb := (am_adjoint w s m (am_one_right w rc)).symm.trans (test x u m)
  exact ⟨fun h => w.1 _ _ (cb.mp (w.1 _ _ h)),fun h => w.1 _ _ (cb.mpr (w.1 _ _ h))⟩

theorem am_anti (w : rw_marked Q e o f M D P) (sa : am_star Q e o a u)
    (sb : am_star Q e o b v) (ab : am_mul Q e o a b c) (vu : am_mul Q e o v u t) :
    am_star Q e o c t := by
  have rb := am_star_axis w sb
  apply (am_character w (am_closed w ab rb)).mpr
  intro x z m
  obtain ⟨y,bx,_⟩ := am_total w rb x
  obtain ⟨r,ay,_⟩ := am_total w (am_star_axis w sa) y
  have zr := am_congr w m (am_compose w ab bx ay) am_refl am_refl
  exact (zr e).trans (((am_character w (am_star_axis w sa)).mp sa y r ay).trans
    (am_adjoint w sb bx vu))

theorem am_skew_witness (w : rw_marked Q e o f M D P) :
    ∃ i j, am_star Q e o i j ∧ ¬ SameRow Q i j := by
  obtain ⟨T,i,j,p,ei,je,ne⟩ := w.2.2.2.2.2.2.2.1
  exact ⟨i,j,.inr ⟨_,_,p,ei,je⟩,ne⟩

#print axioms am_star
#print axioms am_star_one
#print axioms am_star_zero
#print axioms am_star_rev
#print axioms am_star_axis
#print axioms am_star_congr
#print axioms am_star_total
#print axioms am_star_move
#print axioms am_adjoint
#print axioms am_character
#print axioms am_anti
#print axioms am_skew_witness
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
