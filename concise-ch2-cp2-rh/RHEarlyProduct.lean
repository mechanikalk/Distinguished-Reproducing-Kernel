import RHEarlyAction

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


/-- Multiply by reading the reversed unit comparison and then one
    more cell. The first reading supplies the adjoint of x, which
    cancels the reversal inherent in the second reading. -/
theorem early_product (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o) (off : ¬ ∀ y, Contact.A Q e y)
    (ea : Contact.A Q e a) (ex : Contact.A Q e x) (z : X) :
    am_mul Q e o a x z ↔ ∃ u, RawRead Q e x e u ∧ RawRead Q e u a z := by
  obtain ⟨v,xv,vx,_⟩ := raw_involution sym loop run ex
  have step {u t : X} (ux : RawRead Q e u e x) (ax : am_mul Q e o a x t) :
      RawRead Q e u a t := by
    rcases (early_action sym loop run zero off).mp ax with ⟨za,zt⟩|⟨_,_,p,h,k⟩
    · exact ⟨.inr (fun ⟨i,_,g⟩ => zt i g),fun _ _ _ i j _ _ =>
        ⟨fun g => (za i (sym _ _ g)).elim,fun g => (zt j (sym _ _ g)).elim⟩,.inl zt⟩
    have et := frame_direction.mpr ((p.1.2.2 k e).mp (frame_direction.mp ex))
    exact raw_of_match sym loop run et (raw_second ux.2.1 (rb_shift_back (sc_swap sym p)) h k)
  refine ⟨fun ax => ⟨v,xv,step vx ax⟩,?_⟩
  rintro ⟨u,xu,uaz⟩
  have ux := raw_of_match sym loop run ex (raw_flip (raw_transpose sym xu.2.1))
  obtain ⟨t,ax⟩ := early_total sym loop run zero ea x
  have tz := raw_unique sym loop run (step ux ax) uaz
  rcases (early_action sym loop run zero off).mp ax with ⟨za,zt⟩|⟨_,_,p,h,k⟩
  · exact (early_action sym loop run zero off).mpr
      (.inl ⟨za,fun i g => zt i ((tz i).mpr g)⟩)
  obtain ⟨_,q,sat⟩ := ge_saturate p
  exact am_of q (sat _ _ _ h am_refl) (sat _ _ _ k tz)

/-- Composition implements multiplication on every input. -/
theorem early_compose (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o) (off : ¬ ∀ y, Contact.A Q e y)
    (ab : am_mul Q e o a b c) (bx : am_mul Q e o b x y)
    (ay : am_mul Q e o a y z) : am_mul Q e o c x z := by
  rcases (early_action sym loop run zero off).mp ab with ⟨za,zc⟩|⟨_,_,p,ha,bc⟩
  · rcases (early_action sym loop run zero off).mp ay with ⟨_,zz⟩|⟨_,_,r,ea,_⟩
    · exact (early_action sym loop run zero off).mpr (.inl ⟨zc,zz⟩)
    exact ((sc_origin r ea).mpr za e loop).elim
  obtain ⟨v,yv⟩ := p.1.1 y
  have vz := early_single sym loop run zero off (am_of p ha yv) ay
  rcases (early_action sym loop run zero off).mp bx with ⟨zb,zy⟩|⟨_,_,q,h,k⟩
  · have zv := (sc_origin p yv).mp zy
    exact (early_action sym loop run zero off).mpr
      (.inl ⟨(sc_origin p bc).mp zb,fun i g => zv i ((vz i).mpr g)⟩)
  obtain ⟨_,r,sat⟩ := ge_saturate p
  exact am_of (sc_join q r) ⟨b,h,sat _ _ _ bc am_refl⟩ ⟨y,k,sat _ _ _ yv vz⟩

theorem early_assoc (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o) (off : ¬ ∀ y, Contact.A Q e y)
    (ab : am_mul Q e o a b c) (bx : am_mul Q e o b x y)
    (cx : am_mul Q e o c x u) (ay : am_mul Q e o a y v) : SameRow Q u v :=
  early_single sym loop run zero off cx (early_compose sym loop run zero off ab bx ay)

#print axioms early_product
#print axioms early_compose
#print axioms early_assoc
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
