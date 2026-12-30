import RHStepAccess

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}


/-- Auxiliary property of changes used in this proof. Only the second
    input has to be silent at f. The direction has to contact e. -/
def StepForward (Q : X → X → Prop) (e f : X) (M : X → X → Prop) :=
  (∀ x, ∃ u, M x u) ∧
  (∀ {k x a u v}, Q k e → sx_quiet Q f a → M x u → M a v →
    Same Q k x a → Same Q k u v) ∧
  ∀ {x y}, M x y → Same Q f x y

theorem step_forward (sym : ∀ x y, Q x y → Q y x) (rows : ∀ x y, Contact.Row Q x y ↔
      ∃ u, LocalStep Q e f x u ∧ LocalStep Q e f y u)
    (ax : ∀ k x a u v, Q k e → sx_quiet Q f a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) :
    StepForward Q e f (LocalStep Q e f) := by
  refine ⟨step_total rows,?_,?_⟩
  · intro k x a u v ke fa xu av h
    exact (frame_directional sym).mp (ax k x a u v ke fa ((frame_directional sym).mpr h) xu av)
  rintro x y ⟨_,_,_,same,_⟩
  exact (frame_directional sym).mp same

theorem step_conjugate (sym : ∀ x y, Q x y → Q y x)
    (m : StepForward Q e f M) (p : sc_pair Q H G) :
    StepForward Q e f (fun x y => ∃ a b, H a x ∧ M a b ∧ H b y) := by
  refine ⟨?_,?_,?_⟩
  · intro x
    obtain ⟨a,ax⟩ := p.1.2.1 x
    obtain ⟨b,ab⟩ := m.1 a
    obtain ⟨y,by'⟩ := p.1.1 b
    exact ⟨y,a,b,ax,ab,by'⟩
  · rintro k x y u v ke fy ⟨a,b,ax,ab,bu⟩ ⟨c,d,cy,cd,dv⟩ h
    exact hs_pair_same sym (rb_shift_back p) bu dv
      (m.2.1 ke (oc_quiet sym (rb_shift_back p) cy fy) ab cd (hs_pair_same sym p ax cy h))
  rintro x y ⟨a,b,ax,ab,by'⟩
  exact hs_pair_same sym (rb_shift_back p) ax by' (m.2.2 ab)

theorem step_silent (m : StepForward Q e f M) (h : M x u)
    (fx : sx_quiet Q f x) : sx_quiet Q f u :=
  fun t ft ut => fx t ft ((m.2.2 h t ft).mpr ut)

theorem step_travel (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o)
    (rows : ∀ x y, Contact.Row Q x y ↔
      ∃ u, LocalStep Q e f x u ∧ LocalStep Q e f y u)
    (ax : ∀ k x a u v, Q k e → sx_quiet Q f a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v)
    (we : Q w e) (fw : sx_quiet Q f w) (step : LocalStep Q e f o r)
    (fr : sx_quiet Q f r) (live : ¬ Origin Q r) :
    ∃ N, StepForward Q e f N ∧ N o w ∧
      ∀ {x y u v}, N x u → N y v → Contact.Row Q u v → Contact.Row Q x y := by
  obtain ⟨_,_,p,rw⟩ := step_scale sym loop run zero rows we fw fr live
  obtain ⟨_,q,h,oo⟩ := lift_keep_blank zero p rw
  refine ⟨_,step_conjugate sym (step_forward sym rows ax) q,⟨o,r,oo,step,h⟩,?_⟩
  rintro x y u v ⟨a,b,ax,ab,bu⟩ ⟨c,d,cy,cd,dv⟩ same
  have bd := rw_pair_congr (rb_shift_back q) bu dv same
  exact rw_pair_congr q ax cy (step_cancel rows ab cd bd)

#print axioms StepForward
#print axioms step_forward
#print axioms step_conjugate
#print axioms step_silent
#print axioms step_travel
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
