import RHStableReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q R S T H G A B : X → X → Prop}
variable {x y u v i j k z o e f a b c d p q r s t w g h m n l : X}


theorem affine_sym (h : Contact.Agree Q k x y) : Contact.Agree Q k y x :=
  fun t kt => (h t kt).symm

theorem affine_chain (h : Contact.Agree Q k x y) (g : Contact.Agree Q k y z) :
    Contact.Agree Q k x z :=
  fun t kt => (h t kt).trans (g t kt)

theorem affine_flip (diff : ¬ Contact.A Q k j) : ¬ Contact.A Q j k :=
  fun jk => diff (local_incidence jk)

variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
variable (live : ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)
include bare live


/-- A single pair of points distinguishes two directions. -/
theorem affine_gap (kk : Q k k) (jj : Q j j)
    (xy : Contact.Agree Q k x y) (miss : ¬ Contact.Agree Q j x y) :
    ¬ Contact.A Q k j := by
  intro kj
  obtain ⟨_,_,p,m⟩ := overlap_reach live (bare_symmetric bare) kk kj jj
  exact miss (fun t jt => xy t (local_incidence ((p.1.2.2 m t).mpr (local_incidence jt))))

omit live in
theorem affine_active (ee : Q e e) (off : ∀ t, Contact.A Q e t → ¬ Q k t)
    (diff : ¬ Contact.A Q k j) : ¬ (∀ t, Contact.A Q e t → ¬ Q j t) := by
  intro silent
  exact diff (.inr (fun ⟨_,kt,jt⟩ =>
    diff (.inl (bare_silent_meet bare ee silent off jt kt))))

theorem affine_separate (kk : Q k k) (jj : Q j j) (diff : ¬ Contact.A Q k j)
    (kx : Contact.Agree Q k x y) (jx : Contact.Agree Q j x y) :
    Contact.Row Q x y := by
  obtain ⟨_,ee,_,off⟩ := overlap_perpendicular bare live kk
  exact (stable_separation bare live ee kk off jj (affine_active bare ee off diff)).mpr
    ⟨fun no => no kx,fun no => no jx⟩

/-- Intersect two prescribed readings under double negation.
    Project when one is silent and look for a common contact otherwise. -/
theorem affine_cut (kk : Q k k) (jj : Q j j) (diff : ¬ Contact.A Q k j) (x y : X) :
    ¬ ¬ ∃ z, Contact.Agree Q k x z ∧ Contact.Agree Q j y z := by
  intro no
  have sym := bare_symmetric bare
  obtain ⟨o,_,_,zero,_⟩ := (bare k k k).mp kk
  have get {u v a b : X} (aa : Q a a) (bb : Q b b) (gap : ¬ Contact.A Q a b)
      (absent : ¬ ∃ z, Contact.Agree Q a u z ∧ Contact.Agree Q b v z) :
      ¬ (∀ t, Contact.A Q a t → ¬ Q u t) := by
    intro quiet
    obtain ⟨_,ee,back,off⟩ := overlap_perpendicular bare live aa
    apply stable_project bare live bb zero (affine_active bare ee off gap) v
    rintro ⟨z,ez,vz⟩
    exact absent ⟨z,fun t at' => ⟨fun ut => (quiet t at' ut).elim,
      fun zt => (pencil_quiet bare live ee back ez t at' zt).elim⟩,vz⟩
  apply get kk jj diff no
  intro t kt xt
  apply get (u:=y) (v:=x) jj kk (affine_flip diff) (fun ⟨z,s,r⟩ => no ⟨z,r,s⟩)
  intro u ju yu
  have tu : Contact.A Q t u := by
    right
    rintro ⟨z,tz,uz⟩
    exact no ⟨z,pencil_agree_hit bare live kk kt xt (sym _ _ tz),
      pencil_agree_hit bare live jj ju yu (sym _ _ uz)⟩
  obtain ⟨_,_,p,m⟩ := overlap_reach live sym kk kt (sym _ _ xt)
  obtain ⟨_,_,q,n⟩ := overlap_reach live sym jj ju (sym _ _ yu)
  have ku := local_incidence ((p.1.2.2 m u).mpr (local_incidence tu))
  exact diff ((q.1.2.2 n k).mpr ku)

/-- Two parallel sides project to a common ordered pair. -/
theorem affine_box (kk : Q k k) (jj : Q j j) (diff : ¬ Contact.A Q k j)
    (ab : Contact.Agree Q k a b) (cd : Contact.Agree Q k c d)
    (ac : Contact.Agree Q j a c) (bd : Contact.Agree Q j b d) :
    ¬ ¬ ActiveLink Q a b c d := by
  intro no
  obtain ⟨e,ee,_,off⟩ := overlap_perpendicular bare live kk
  obtain ⟨o,_,_,zero,_⟩ := (bare k k k).mp kk
  have act := affine_active bare ee off diff
  apply stable_project bare live jj zero act a
  rintro ⟨p,ep,ap⟩
  apply stable_project bare live jj zero act b
  rintro ⟨q,eq,bq⟩
  have first : ActiveLink Q a b p q :=
    fun _ good => good e ee k k kk off j a b p q act ab ep eq ap bq
  have second : ActiveLink Q c d p q :=
    fun _ good => good e ee k k kk off j c d p q act cd ep eq
      (affine_chain (affine_sym ac) ap) (affine_chain (affine_sym bd) bq)
  exact no (active_join first (active_rev second))

/-- Exchange the middle points of a noncollinear rectangle. -/
theorem affine_swap (kk : Q k k) (jj : Q j j) (diff : ¬ Contact.A Q k j)
    (ab : Contact.Agree Q k a b) (ac : Contact.Agree Q j a c)
    (edge : ActiveLink Q a b c d) : ¬ ¬ ActiveLink Q a c b d := by
  intro no
  apply pencil_weak bare live kk edge ab
  intro cd
  apply (stable_sides bare live j edge).mp (fun h => h ac)
  intro bd
  exact affine_box bare live jj kk (affine_flip diff) ac bd ab cd no

#print axioms affine_sym
#print axioms affine_chain
#print axioms affine_flip
#print axioms affine_gap
#print axioms affine_active
#print axioms affine_separate
#print axioms affine_cut
#print axioms affine_box
#print axioms affine_swap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
