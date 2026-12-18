import RHEchoRead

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

/-- On a single direction any contact with the reference separates
    rows, including the case of a blank. -/
theorem echo_separate (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (ik : Q i k) (ix : Contact.A Q i x) (iy : Contact.A Q i y)
    (same : Contact.Agree Q k x y) : Contact.Row Q x y := by
  have hit {a b s} (ia : Contact.A Q i a) (ib : Contact.A Q i b)
      (ab : Contact.Agree Q k a b) (as' : Q a s) : Contact.Row Q a b := by
    obtain ⟨_,_,q,h⟩ := echo_move sym p ik ia as'
    obtain ⟨t,kt⟩ := q.2.1.1 k
    have at' := (q.2.2 h kt).mp ik
    have bt := (ab t (frame_direction.mpr ((q.2.1.2.2 kt k).mp am_unit))).mp at'
    exact ge_touch (frame_direction.mp ((echo_line sym p ik ia as' b).mp ib)) at' bt
  intro s
  exact ⟨fun xs => (hit ix iy same xs s).mp xs,
    fun ys => (hit iy ix (fun i ki => (same i ki).symm) ys s).mp ys⟩

/-- Only the f reading on the unit contact is required to
    separate rows here. No global coordinate injectivity. -/
theorem echo_anchor (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (one : ∀ i j, Q i e → Q j e → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f) (exy : Contact.Agree Q e x y)
    (l : LocalAnchor Q e f d x u) (r : LocalAnchor Q e f d y v) :
    Contact.Agree Q e u v := by
  obtain ⟨_,a,b,c,w,ea,xa,fb,ab,ce,bc,ew,wc,uw⟩ := l
  obtain ⟨_,i,j,h,z,ei,yi,fj,ij,he,jh,ez,zh,vz⟩ := r
  have ai : Contact.Row Q a i := by
    have read : Contact.Agree Q e a i := fun t et =>
      (xa t et).symm.trans ((exy t et).trans (yi t et))
    obtain ⟨m,em,dirs,_⟩ := normalize_target sym p (sym _ _ de)
    exact echo_separate sym p em ea ei (fun t mt => read t
      (local_incidence ((dirs t).mpr (local_incidence mt))))
  have bj := echo_separate sym p (sym _ _ df) fb fj
    (fun t dt => (ab t dt).symm.trans ((ai t).trans (ij t dt)))
  have ch := one c h ce he (fun t ft => (bc t ft).symm.trans ((bj t).trans (jh t ft)))
  have wz := echo_separate sym p (sym _ _ de) ew ez
    (fun t dt => (wc t dt).trans ((ch t).trans (zh t dt).symm))
  exact fun t et => (uw t et).trans ((wz t).trans (vz t et).symm)

#print axioms echo_separate
#print axioms echo_anchor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
