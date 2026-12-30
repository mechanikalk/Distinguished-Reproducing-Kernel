import RHEarlyProduct

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}


theorem early_mul_move (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o) (off : ¬ ∀ y, Contact.A Q e y)
    (ax : am_mul Q e o a x z) (ab : SameRow Q a b) (xy : SameRow Q x y)
    (zu : SameRow Q z u) : am_mul Q e o b y u := by
  rcases (early_action sym loop run zero off).mp ax with ⟨za,zz⟩|⟨_,_,p,h,k⟩
  · exact (early_action sym loop run zero off).mpr
      (.inl ⟨fun t g => za t ((ab t).mpr g),fun t g => zz t ((zu t).mpr g)⟩)
  obtain ⟨v,yv⟩ := p.1.1 y
  have vz := rw_pair_congr p yv k (am_rev xy)
  obtain ⟨_,q,sat⟩ := ge_saturate p
  exact am_of q (sat _ _ _ h ab) (sat _ _ _ yv (am_trans vz zu))

/-- Reversal reverses products even before commutation is known. -/
theorem early_star_product (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o) (off : ¬ ∀ y, Contact.A Q e y)
    (ax : am_mul Q e o a x z) (ab : am_star Q e o a b)
    (xy : am_star Q e o x y) (zu : am_star Q e o z u) : am_mul Q e o y b u := by
  obtain ⟨ea,ra⟩ := (early_star_iff sym loop run zero off).mp ab
  obtain ⟨ex,rx⟩ := (early_star_iff sym loop run zero off).mp xy
  have rz := ((early_star_iff sym loop run zero off).mp zu).2
  obtain ⟨v,xv,va⟩ := (early_product sym loop run zero off ea ex z).mp ax
  have vy := raw_unique sym loop run xv rx
  have ba := raw_of_match sym loop run ea (raw_flip (raw_transpose sym ra.2.1))
  refine (early_product sym loop run zero off rx.1 ra.1 u).mpr ⟨a,ba,?_⟩
  have m : Contact.Match Q a y a v :=
    fun _ _ p _ _ ai aj => (rw_column sym vy).symm.trans (sc_row (repeat_paired.mp p) ai aj v)
  exact raw_of_match sym loop run rz.1 (raw_chain m (raw_chain (raw_transpose sym va.2.1) rz.2.1))

/-- Commutation follows from the perpendicular symmetry together with
    the reversible change. This does not use a placement or a phase. -/
theorem early_order (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (run : Contact.Reproduce Q e) (slide : Slide Q f N) (oe : N o e) :
    hs_pair_order Q := by
  have nf : ¬ Origin Q f := fun z => (rot.1.origin fe).mp z e loop
  have off := ge_off sym nf (fun t et => hs_perp_line rot fe (rw_align et))
  intro H G A B x a b c d p q xa ab xc cd
  exact hs_pencil_commute sym rot fe zero slide oe
    (fun h => hs_closure_axes zero sym (repeat_closure sym loop run) h) off p q xa ab xc cd

theorem early_mul_comm (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o) (off : ¬ ∀ y, Contact.A Q e y)
    (comm : hs_pair_order Q) (ex : Contact.A Q e x) (ax : am_mul Q e o a x z) :
    am_mul Q e o x a z := by
  obtain ⟨u,xa⟩ := early_total sym loop run zero ex a
  have uz : SameRow Q u z := by
    have blank {i j} (zi : Origin Q i) (zj : Origin Q j) : SameRow Q i j :=
      fun t => ⟨fun h => (zi t h).elim,fun h => (zj t h).elim⟩
    rcases (early_action sym loop run zero off).mp ax with ⟨za,zz⟩|⟨_,_,p,h,k⟩ <;>
      rcases (early_action sym loop run zero off).mp xa with ⟨zx,zu⟩|⟨_,_,q,r,s⟩
    · exact blank zu zz
    · exact blank ((sc_origin q s).mp za) zz
    · exact blank zu ((sc_origin p k).mp zx)
    exact comm p q h s r k
  exact early_mul_move sym loop run zero off xa am_refl am_refl uz

#print axioms early_mul_move
#print axioms early_star_product
#print axioms early_order
#print axioms early_mul_comm
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
