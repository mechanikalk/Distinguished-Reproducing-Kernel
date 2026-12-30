import RHEarlyAdjoint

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


/-- The earlier multiplication relation is entirely determined by
    contacts and paired changes, including its values away from the axis. -/
theorem early_action (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o) (off : ¬ ∀ y, Contact.A Q e y) :
    am_mul Q e o a x z ↔ (Origin Q a ∧ Origin Q z) ∨
      ∃ H G, sc_pair Q H G ∧ H e a ∧ H x z := by
  constructor
  · rintro (⟨ao,zo⟩|⟨_,_,p,ea,xz⟩)
    · exact .inl ⟨fun t h => zero t ((ao t).mp h),fun t h => zero t ((zo t).mp h)⟩
    exact .inr ⟨_,_,early_reflect sym loop run zero off p,ea,xz⟩
  rintro (⟨za,zz⟩|⟨_,_,p,ea,xz⟩)
  · have row {u} (zu : Origin Q u) : SameRow Q u o := fun t =>
      ⟨fun h => (zu t h).elim,fun h => (zero t h).elim⟩
    exact .inl ⟨row za,row zz⟩
  exact am_of p ea xz

/-- A scalar exists at every reference name and acts on every point.
    No slide, perpendicular motion or chart enters the construction. -/
theorem early_total (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o)
    (ea : Contact.A Q e a) (x : X) : ∃ y, am_mul Q e o a x y := by
  rcases contact_reach sym loop run (frame_direction.mp ea) with z|⟨_,_,p,h⟩
  · exact ⟨o,.inl ⟨fun t => ⟨fun u => (z t u).elim,fun u => (zero t u).elim⟩,am_refl⟩⟩
  obtain ⟨y,xy⟩ := p.1.1 x
  exact ⟨y,am_of p h xy⟩

theorem early_single (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o) (off : ¬ ∀ y, Contact.A Q e y)
    (l : am_mul Q e o a x y) (r : am_mul Q e o a x z) : SameRow Q y z := by
  rcases (early_action sym loop run zero off).mp l with ⟨za,zy⟩|⟨_,_,p,ea,xy⟩ <;>
    rcases (early_action sym loop run zero off).mp r with ⟨zb,zz⟩|⟨_,_,q,eb,xz⟩
  · exact fun t => ⟨fun h => (zy t h).elim,fun h => (zz t h).elim⟩
  · exact ((sc_origin q eb).mpr za e loop).elim
  · exact ((sc_origin p ea).mpr zb e loop).elim
  obtain ⟨u,uy⟩ := q.1.2.1 y
  have xu := contact_fixed sym loop off run (sc_join p (rb_shift_back q)) ⟨a,ea,eb⟩ am_refl ⟨y,xy,uy⟩
  exact rw_pair_congr q uy xz (am_rev xu)

theorem early_product_axis (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o) (off : ¬ ∀ y, Contact.A Q e y)
    (ax : am_mul Q e o a x z) (ex : Contact.A Q e x) : Contact.A Q e z := by
  rcases (early_action sym loop run zero off).mp ax with ⟨_,zz⟩|⟨_,_,p,_,xz⟩
  · exact .inr (fun ⟨t,_,zt⟩ => zz t zt)
  exact frame_direction.mpr ((p.1.2.2 xz e).mp (frame_direction.mp ex))

/-- A live scalar has an inverse scalar. Both inverse equations
    use the very same motion run backwards. -/
theorem early_reciprocal (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (o : X)
    (ea : Contact.A Q e a) (live : ¬ Origin Q a) :
    ∃ b, Contact.A Q e b ∧ am_mul Q e o a b e ∧ am_mul Q e o b a e := by
  obtain ⟨H,G,p,h⟩ := (contact_reach sym loop run (frame_direction.mp ea)).resolve_left live
  obtain ⟨b,be⟩ := p.1.2.1 e
  exact ⟨b,frame_direction.mpr ((p.1.2.2 be e).mpr am_unit),
    am_of p h be,am_of (rb_shift_back p) be h⟩

#print axioms early_action
#print axioms early_total
#print axioms early_single
#print axioms early_product_axis
#print axioms early_reciprocal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
