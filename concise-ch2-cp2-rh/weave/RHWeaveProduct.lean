import RHWeaveOrder


set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}



/-- Interchange both slots of a path. -/
theorem weave_swap (h : SharedContact Q e a x u) : SharedContact Q a e u x := by
  obtain ⟨xu,t,s,et,xt,ts,as',us⟩ := h
  exact ⟨local_incidence xu,s,t,as',us,local_incidence ts,et,xt⟩

theorem weave_transpose (h : ContactPath Q e a x u) : ContactPath Q a e u x := by
  refine ⟨fun k => (h.1 k).symm,?_⟩
  rcases h.2 with ⟨zx,zu⟩|⟨z,b,l,r⟩
  · exact .inl ⟨zu,zx⟩
  exact .inr ⟨b,z,weave_swap l,weave_swap r⟩

theorem weave_rename (xy : Contact.Row Q x y) (h : ContactPath Q e a x u) :
    ContactPath Q e a y u :=
  weave_transpose (inward_name (weave_transpose h) xy)

theorem weave_zero (h : PathMul Q e a x u) (z : Origin Q x) : Origin Q u := by
  rcases h with ⟨_,zu⟩|⟨_,xu⟩
  · exact zu
  exact inward_blank xu z

theorem weave_close (h : PathMul Q e a x u) (ex : Contact.A Q e x) :
    Contact.A Q e u := by
  rcases h with ⟨_,zu⟩|⟨_,xu⟩
  · exact .inr (fun ⟨t,_,ut⟩ => zu t ut)
  exact (xu.1 e).mp ex

/-- Multiplication respects equal rows in both slots. -/
theorem weave_congr (ee : Q e e)
    (all : ∀ k a t i, Q k t → Q a i → Contact.A Q k a →
    ∀ x u v, ContactPath Q k a x u → ContactPath Q k a x v → Contact.Row Q u v)
    (ab : Contact.Row Q a b) (xy : Contact.Row Q x y)
    (h : PathMul Q e a x u) (g : PathMul Q e b y v) : Contact.Row Q u v := by
  rcases h with ⟨za,zu⟩|⟨ea,xu⟩
  · rcases g with ⟨_,zv⟩|⟨eb,_⟩
    · exact fun i => ⟨fun p => (zu i p).elim,fun p => (zv i p).elim⟩
    obtain ⟨i,bi⟩ := single_live eb ee
    exact (za i ((ab i).mpr bi)).elim
  obtain ⟨i,ai⟩ := single_live ea ee
  rcases g with ⟨zb,_⟩|⟨eb,yv⟩
  · exact (zb i ((ab i).mp ai)).elim
  exact all _ _ _ _ ee ai ((ea.1 e).mp (.inl am_refl)) _ _ _ xu
    (weave_rename (am_rev xy) (echo_name (am_rev ab) yv))

/-- Any path naming a multiplier supplies a companion path. -/
theorem weave_partner (ee : Q e e)
    (pairs : ∀ k a t i, Q k t → Q a i → Contact.A Q k a →
      ∃ b, Contact.Paired Q (ContactPath Q k a) (ContactPath Q k b))
    (ea : ContactPath Q e a e a) :
    ∃ b, Contact.Paired Q (ContactPath Q e a) (ContactPath Q e b) := by
  obtain ⟨i,ai⟩ := single_live ea ee
  exact pairs _ _ _ _ ee ai ((ea.1 e).mp (.inl am_refl))

theorem weave_assoc (ee : Q e e)
    (id : ∀ x, ContactPath Q e e x x)
    (pairs : ∀ k a t i, Q k t → Q a i → Contact.A Q k a →
      ∃ b, Contact.Paired Q (ContactPath Q k a) (ContactPath Q k b))
    (h : PathMul Q e a b c) (g : PathMul Q e b x y) (f : PathMul Q e a y z) :
    PathMul Q e c x z := by
  rcases h with ⟨za,zc⟩|⟨ea,bc⟩
  · rcases f with ⟨_,zz⟩|⟨ea,_⟩
    · exact .inl ⟨zc,zz⟩
    obtain ⟨i,ai⟩ := single_live ea ee
    exact (za i ai).elim
  rcases g with ⟨zb,zy⟩|⟨eb,xy⟩
  · exact .inl ⟨inward_blank bc zb,weave_zero f zy⟩
  rcases f with ⟨za,_⟩|⟨_,yz⟩
  · obtain ⟨i,ai⟩ := single_live ea ee
    exact (za i ai).elim
  obtain ⟨_,p⟩ := weave_partner ee pairs ea
  obtain ⟨_,q⟩ := weave_partner ee pairs eb
  have comp := repeat_paired.mpr (sc_join (repeat_paired.mp q) (repeat_paired.mp p))
  exact .inr ⟨incidence_lift comp ⟨b,eb,bc⟩ ⟨b,eb,bc⟩ (id e),
    incidence_lift comp ⟨b,eb,bc⟩ ⟨y,xy,yz⟩ (id x)⟩

#print axioms weave_swap
#print axioms weave_transpose
#print axioms weave_rename
#print axioms weave_zero
#print axioms weave_close
#print axioms weave_congr
#print axioms weave_partner
#print axioms weave_assoc
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
