import RHLiftSeparation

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


/-- On blank rows saturation of the identity provides a change. -/
theorem lift_blanks (za : Origin Q a) (zb : Origin Q b) :
    ∃ T, ContactForward Q f T ∧ T a b := by
  have id : ContactForward Q f Eq := by
    refine ⟨fun x => ⟨x,rfl⟩,?_,?_⟩
    · rintro _ _ _ _ _ _ rfl rfl h
      exact h
    rintro _ _ rfl _ _
    exact Iff.rfl
  exact ⟨_,contact_saturate id,a,rfl,fun t =>
    ⟨fun q => (za t q).elim,fun q => (zb t q).elim⟩⟩

/-- Saturating a paired change allows the blank to retain its name. -/
theorem lift_keep_blank (zero : Origin Q o) (p : sc_pair Q H G) (ab : H a b) :
    ∃ U, sc_pair Q U G ∧ U a b ∧ U o o := by
  obtain ⟨_,q,sat⟩ := ge_saturate p
  obtain ⟨z,oz⟩ := p.1.1 o
  have blank := (sc_origin p oz).mp zero
  exact ⟨_,q,sat _ _ _ ab am_refl,sat _ _ _ oz fun t =>
    ⟨fun h => (blank t h).elim,fun h => (zero t h).elim⟩⟩

/-- Start at the blank and conjugate the unit step to reach a given
    point. No inverse shift or addition law has been assumed. -/
theorem lift_leave (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o)
    (m : ContactForward Q f M) (oe : M o e) (eb : Aligned Q e b) :
    ∃ T, ContactForward Q f T ∧ T o b := by
  rcases contact_reach sym loop run eb with z|⟨_,_,p,h⟩
  · exact lift_blanks zero z
  obtain ⟨_,q,k,oo⟩ := lift_keep_blank zero p h
  exact ⟨_,(contact_conjugate sym m q).1,o,e,oo,oe,k⟩

/-- The preimage of the transverse mark goes to a blank. Use its
    paired changes to reach that blank from any axial point. -/
theorem lift_arrive (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (rot : hs_perp_motion Q R) (fe : R f e) (zero : Origin Q o)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (m : ContactForward Q f M) (oe : M o e) (ea : Aligned Q e a) :
    ∃ T, ContactForward Q f T ∧ T a o := by
  rcases contact_reach sym loop run ea with z|⟨_,_,p,h⟩
  · exact lift_blanks z zero
  obtain ⟨n,nf⟩ := rot.1.right f
  have en := (cover n).resolve_left
    (fun ⟨t,ft,nt⟩ => hs_perp_line rot nf (rw_align ft) nt)
  have nn := (rot.1.edge nf nf).mpr ((rot.1.edge fe fe).mpr loop)
  obtain ⟨_,_,q,k⟩ := (contact_reach sym loop run en).resolve_left (fun z => z n nn)
  obtain ⟨_,r',na,oo⟩ := lift_keep_blank zero (sc_join (rb_shift_back q) p)
    (a:=n) (b:=a) ⟨e,k,h⟩
  obtain ⟨v,nv⟩ := m.1 n
  have z := contact_predecessor sym loop zero rot fe run cover nf m oe nv
  have vo : SameRow Q v o := fun t =>
    ⟨fun vt => (z t vt).elim,fun ot => (zero t ot).elim⟩
  exact ⟨_,(contact_conjugate sym (contact_saturate m) r').1,n,o,na,⟨v,nv,vo⟩,oo⟩

/-- Two forward changes suffice to travel between arbitrary points
    on the unit direction while preserving agreement on every live one. -/
theorem lift_travel (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (rot : hs_perp_motion Q R) (fe : R f e) (zero : Origin Q o)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (m : ContactForward Q f M) (oe : M o e) :
    ∀ a b, Aligned Q e a → Aligned Q e b →
      ∃ T, ContactForward Q f T ∧ T a b := by
  intro a b ea eb
  obtain ⟨U,left,ao⟩ := lift_arrive sym loop run rot fe zero cover m oe ea
  obtain ⟨V,right,ob⟩ := lift_leave sym loop run zero m oe eb
  refine ⟨Chain U V,⟨?_,?_,?_⟩,o,ao,ob⟩
  · intro x
    obtain ⟨u,xu⟩ := left.1 x
    obtain ⟨v,uv⟩ := right.1 u
    exact ⟨v,u,xu,uv⟩
  · rintro _ _ _ _ _ nk ⟨_,l,r⟩ ⟨_,s,t⟩ h
    exact right.2.1 nk r t (left.2.1 nk l s h)
  rintro _ _ ⟨_,l,r⟩ t ft
  exact (left.2.2 l t ft).trans (right.2.2 r t ft)

#print axioms lift_blanks
#print axioms lift_keep_blank
#print axioms lift_leave
#print axioms lift_arrive
#print axioms lift_travel
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
