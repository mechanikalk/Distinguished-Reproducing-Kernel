import RHAffineLines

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


variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
variable (live : ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)
include bare live



/-- A construction off the given line. The two equal displacements
    AB and CD have a common copy XZ. Factoring via E lets us compare
    the remaining sides using only transverse rectangles. -/
theorem affine_lift (kk : Q k k) (ss : Q s s) (tt : Q t t) (uu : Q u u) (vv : Q v v)
    (ks : ¬ Contact.A Q k s) (kt : ¬ Contact.A Q k t) (ku : ¬ Contact.A Q k u)
    (kv : ¬ Contact.A Q k v) (su : ¬ Contact.A Q s u) (sv : ¬ Contact.A Q s v)
    (tu : ¬ Contact.A Q t u) (tv : ¬ Contact.A Q t v) (uv : ¬ Contact.A Q u v)
    (ab : Contact.Agree Q k a b) (ac : Contact.Agree Q k a c)
    (ae : Contact.Agree Q s a e) (eb : Contact.Agree Q t e b)
    (link : ActiveLink Q a b c d) : ¬ ¬ ActiveLink Q a c b d := by
  intro no
  apply affine_cut bare live uu vv uv a c
  rintro ⟨x,ax,cx⟩
  apply affine_cut bare live kk uu ku x b
  rintro ⟨z,xz,bz⟩
  apply affine_box bare live kk uu ku ab xz ax bz
  intro abxz
  apply affine_box bare live uu kk (affine_flip ku) ax bz ab xz
  intro axbz
  apply pencil_weak bare live kk link ab
  intro cd
  apply affine_swap bare live kk vv kv cd cx (active_join (active_rev link) abxz)
  intro cxdz
  apply affine_cut bare live ss uu su x e
  rintro ⟨p,xp,ep⟩
  apply affine_box bare live ss uu su ae xp ax ep
  intro aexp
  apply affine_box bare live uu ss (affine_flip su) ax ep ae xp
  intro axep
  apply affine_cut bare live ss kk (affine_flip ks) c e
  rintro ⟨q,cq,eq⟩
  apply affine_box bare live ss kk (affine_flip ks) ae cq ac eq
  intro aecq
  apply affine_box bare live kk ss ks ac eq ae cq
  intro aceq
  apply affine_swap bare live ss vv sv cq cx (active_join (active_rev aecq) aexp)
  intro cxqp
  apply affine_swap bare live uu tt (affine_flip tu) ep eb (active_join (active_rev axep) axbz)
  intro ebpz
  apply pencil_weak bare live tt ebpz eb
  intro pz
  apply pencil_weak bare live vv cxqp cx
  intro qp
  have qpdz := active_join (active_rev cxqp) cxdz
  apply affine_swap bare live vv tt (affine_flip tv) (affine_sym qp) pz (projection_flip qpdz)
  intro pzqd
  apply affine_swap bare live tt kk (affine_flip kt) eb eq (active_join ebpz pzqd)
  intro eqbd
  exact no (active_join aceq eqbd)

/-- The four lines from E supply all directions required in the
    construction. Distinctness comes from the original four rows. -/
theorem affine_collinear (kk : Q k k) (ab : Contact.Agree Q k a b)
    (ac : Contact.Agree Q k a c) (ad : Contact.Agree Q k a d)
    (nac : ¬ Contact.Row Q a c)
    (nad : ¬ Contact.Row Q a d) (nbc : ¬ Contact.Row Q b c)
    (nbd : ¬ Contact.Row Q b d) (ncd : ¬ Contact.Row Q c d)
    (link : ActiveLink Q a b c d) : ¬ ¬ ActiveLink Q a c b d := by
  intro no
  have line := affine_line bare live ⟨k,k,kk⟩
  apply affine_outside bare kk a
  rintro ⟨e,out⟩
  apply line a e
  rintro ⟨s,ss,ae⟩
  apply line b e
  rintro ⟨t,tt,be⟩
  apply line c e
  rintro ⟨u,uu,ce⟩
  apply line d e
  rintro ⟨v,vv,de⟩
  have outB : ¬ Contact.Agree Q k b e := fun h => out (affine_chain ab h)
  have outC : ¬ Contact.Agree Q k c e := fun h => out (affine_chain ac h)
  have outD : ¬ Contact.Agree Q k d e := fun h => out (affine_chain ad h)
  exact affine_lift bare live kk ss tt uu vv
    (affine_flip (affine_gap bare live ss kk ae out))
    (affine_flip (affine_gap bare live tt kk be outB))
    (affine_flip (affine_gap bare live uu kk ce outC))
    (affine_flip (affine_gap bare live vv kk de outD))
    (affine_fan bare live kk ss uu ac out ae ce nac)
    (affine_fan bare live kk ss vv ad out ae de nad)
    (affine_fan bare live kk tt uu (affine_chain (affine_sym ab) ac) outB be ce nbc)
    (affine_fan bare live kk tt vv (affine_chain (affine_sym ab) ad) outB be de nbd)
    (affine_fan bare live kk uu vv (affine_chain (affine_sym ac) ad) outC ce de ncd)
    ab ac ae (affine_sym be) link no

#print axioms affine_lift
#print axioms affine_collinear
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
