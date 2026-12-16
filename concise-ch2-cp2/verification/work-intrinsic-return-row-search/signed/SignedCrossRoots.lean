import SignedCrossFactor

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}

/-- Products of two squares can be expressed as a square. Saturate
    only the final motion so that the destination name is exact. -/
theorem hs_compose_squares (comm : hs_pair_order Q)
    (p : sc_pair Q A B) (h : sc_pair Q H G)
    (ei : A e i) (ix : A i x) (xb : H x b) (bv : H b v) (vy : SameRow Q v y) :
    ∃ U V t, sc_pair Q U V ∧ U e t ∧ U t y := by
  obtain ⟨t,it⟩ := h.1.1 i
  obtain ⟨q,tq⟩ := p.1.1 t
  obtain ⟨w,qw⟩ := h.1.1 q
  have qb := comm h p it tq ix xb
  have wv := rw_pair_congr h qw bv qb
  obtain ⟨U,m,sat⟩ := ge_saturate (sc_join p h)
  exact ⟨U,_,t,m,sat _ _ _ ⟨i,ei,it⟩ (fun _ => Iff.rfl),
    sat _ _ _ ⟨q,tq,qw⟩ (fun k => (wv k).trans (vy k))⟩

/-- The third use of closure is on the class of actual square
    destinations. No length or word of moves is supplied. -/
theorem hs_order_roots (sym : ∀ x y, Q x y → Q y x)
    (zero : Origin Q o) (comm : hs_pair_order Q)
    (off : ¬ ∀ y, Aligned Q e y) (ne : ¬ Origin Q e) (all : hs_axis_closure Q e) :
    ∀ a, Aligned Q e a → Origin Q a ∨ ∃ H G i, sc_pair Q H G ∧ H e i ∧ H i a := by
  have axes : ∀ {a}, Aligned Q e a → SameRow Q o a ∨ ∃ H G, pmv_pair Q H G ∧ H e a :=
    fun al => hs_closure_axes zero sym all al
  let S := fun x => ∃ A B i, sc_pair Q A B ∧ A e i ∧ A i x
  have init : S e := ⟨Eq,Eq,e,sc_refl Q,rfl,rfl⟩
  refine all S init ?_
  rintro H G h x z y ⟨A,B,i,p,ei,ix⟩ xz leg
  obtain ⟨U,D,u,d,forward,backward⟩ :=
    hs_cross_squares sym comm axes off all ne h
  rcases leg with zy|yz
  · obtain ⟨b,xb⟩ := d.1.1 x
    obtain ⟨v,bv⟩ := d.1.1 b
    exact hs_compose_squares comm p d ei ix xb bv
      (forward x z y xz zy b v xb bv)
  obtain ⟨b,xb⟩ := u.1.1 x
  obtain ⟨v,bv⟩ := u.1.1 b
  exact hs_compose_squares comm p u ei ix xb bv
    (backward x z y xz yz b v xb bv)

/-- In the geometric frame, the commutation used above is a consequence
    of the two prescribed motions and the first application of closure. -/
theorem hs_closure_roots (sym : ∀ x y, Q x y → Q y x)
    (rot : hs_perp_motion Q R) (fe : R f e) (zero : Origin Q o)
    (slide : Slide Q f N) (oe : N o e)
    (off : ¬ ∀ y, Aligned Q e y) (ne : ¬ Origin Q e) (all : hs_axis_closure Q e) :
    ∀ a, Aligned Q e a → Origin Q a ∨ ∃ H G i, sc_pair Q H G ∧ H e i ∧ H i a := by
  have axes : ∀ {a}, Aligned Q e a → SameRow Q o a ∨ ∃ H G, pmv_pair Q H G ∧ H e a :=
    fun al => hs_closure_axes zero sym all al
  refine hs_order_roots sym zero ?_ off ne all
  intro H G A B x a b c d h m xa ab xc cd
  exact hs_pencil_commute sym rot fe zero slide oe axes off h m xa ab xc cd

/-- A double step reaches its endpoint by crossing once each way.
    This direction needs only contact symmetry and the square witnesses. -/
theorem hs_roots_close (sym : ∀ x y, Q x y → Q y x)
    (roots : ∀ a, Aligned Q e a → Origin Q a ∨ ∃ H G i, sc_pair Q H G ∧ H e i ∧ H i a) :
    hs_axis_closure Q e := by
  intro S se stable a al
  rcases roots a al with blank|⟨H,G,i,h,ei,ia⟩
  · exact .inl blank
  obtain ⟨b,bi⟩ := h.2.1.2.1 i
  have sb := stable H G h e i b se ei (.inr bi)
  exact .inr (stable G H (sc_swap sym h) b i a sb bi (.inl ia))

/-- Exact strength of the closure clause prior to field recovery. -/
theorem hs_closure_iff (sym : ∀ x y, Q x y → Q y x)
    (rot : hs_perp_motion Q R) (fe : R f e) (zero : Origin Q o)
    (slide : Slide Q f N) (oe : N o e)
    (off : ¬ ∀ y, Aligned Q e y) (ne : ¬ Origin Q e) :
    hs_axis_closure Q e ↔
      ∀ a, Aligned Q e a → Origin Q a ∨ ∃ H J i, pmv_pair Q H J ∧ H e i ∧ H i a := by
  constructor
  · intro all a al
    rcases hs_closure_roots sym rot fe zero slide oe off ne all a al with blank|⟨H,G,i,h,ei,ia⟩
    · exact .inl blank
    exact .inr ⟨H,G,i,pmv_of h,ei,ia⟩
  intro roots
  have axes : ∀ {a}, Aligned Q e a → SameRow Q o a ∨ ∃ H G, pmv_pair Q H G ∧ H e a :=
    fun al => hs_pencil_axes zero roots al
  apply hs_roots_close sym
  intro a al
  rcases roots a al with blank|⟨H,G,i,h,ei,ia⟩
  · exact .inl blank
  exact .inr ⟨H,G,i,rw_motion_reflect sym axes off h,ei,ia⟩

#print axioms hs_compose_squares
#print axioms hs_order_roots
#print axioms hs_closure_roots
#print axioms hs_roots_close
#print axioms hs_closure_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
