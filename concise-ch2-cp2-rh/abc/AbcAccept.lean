import AbcGapImage
import AbcResidual

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

variable {A B C : X → Prop}

/-- The same three tests on the coefficients and their sum,
    now with an arbitrary common multiplier. -/
def AbcAccept (Q : X → X → Prop) (e o a b : X) (A B C : X → Prop) (s d : X) : Prop :=
  ∃ i j k, AbcGapProbe Q e o a b s d i j k ∧ A i ∧ B j ∧ C k

theorem abc_accept_iff (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r)
    (ia : AbcImage Q e o a A) (ib : AbcImage Q e o b B) (ic : AbcImage Q e o c C)
    (hs : rc_count Q e o s) (hd : rc_count Q e o d) (sd : am_mul Q e o s d z) :
    AbcAccept Q e o a b A B C s d ↔ CountDvd Q e o n z := by
  constructor
  · rintro ⟨i,j,k,probe,ai,bj,ck⟩
    exact (abc_probe_iff w point hs hd sd probe).mpr
      ⟨(abc_image_read w ia i).mp ai,(abc_image_read w ib j).mp bj,(abc_image_read w ic k).mp ck⟩
  intro nz
  obtain ⟨i,j,k,probe⟩ := abc_probe_total w point hs hd
  obtain ⟨ai,bj,ck⟩ := (abc_probe_iff w point hs hd sd probe).mp nz
  exact ⟨i,j,k,probe,(abc_image_read w ia i).mpr ai,(abc_image_read w ib j).mpr bj,
    (abc_image_read w ic k).mpr ck⟩

/-- Moving the gap by t before testing s has the same effect
    as testing the original gap by their composite. -/
theorem abc_accept_compose (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r)
    (ia : AbcImage Q e o a A) (ib : AbcImage Q e o b B) (ic : AbcImage Q e o c C)
    (hs : rc_count Q e o s) (ht : rc_count Q e o t) (hd : rc_count Q e o d)
    (st : am_mul Q e o s t x) (td : am_mul Q e o t d y) :
    AbcAccept Q e o a b A B C x d ↔ AbcAccept Q e o a b A B C s y := by
  have hy := count_mul w ht hd td
  obtain ⟨z,_,sy⟩ := cd_mul w hs hy
  exact (abc_accept_iff w point ia ib ic (count_mul w hs ht st) hd (am_compose w st td sy)).trans
    (abc_accept_iff w point ia ib ic hs hy sy).symm

/-- No quotient is specified by the reading. Test the output
    at the two candidate generators themselves to force agreement. -/
def AbcAcceptsImage (Q : X → X → Prop) (e o a b : X) (A B C : X → Prop) (s u : X) : Prop :=
  ∀ d, rc_count Q e o d → (AbcAccept Q e o a b A B C s d ↔ CountDvd Q e o u d)

theorem abc_accepts_image (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r)
    (ia : AbcImage Q e o a A) (ib : AbcImage Q e o b B) (ic : AbcImage Q e o c C)
    (hs : rc_count Q e o s) :
    ∃ g u t, CountGCD Q e o n s g ∧ (¬ SameRow Q g o) ∧
      rc_count Q e o u ∧ (¬ SameRow Q u o) ∧ rc_count Q e o t ∧
      am_mul Q e o g u n ∧ am_mul Q e o g t s ∧ CountCoprime Q e o u t ∧
      AbcAcceptsImage Q e o a b A B C s u ∧
      ∀ v, rc_count Q e o v → AbcAcceptsImage Q e o a b A B C s v → SameRow Q u v := by
  obtain ⟨_,_,hn,nn,_⟩ := abc_positive w point
  obtain ⟨g,u,t,gcd,ng,hu,nu,ht,gu,gt,cop,test,uniq⟩ := abc_residual_data w hn nn hs
  refine ⟨g,u,t,gcd,ng,hu,nu,ht,gu,gt,cop,?_,?_⟩
  · intro d hd
    obtain ⟨z,_,sd⟩ := cd_mul w hs hd
    exact (abc_accept_iff w point ia ib ic hs hd sd).trans (test d z hd sd)
  intro v hv other
  exact uniq v hv (fun d _ hd sd => (abc_accept_iff w point ia ib ic hs hd sd).symm.trans
    (other d hd))

/-- For two motions recover the residual in stages. The second
    stage uses only the row forced by the first image. -/
theorem abc_accepts_step (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r)
    (ia : AbcImage Q e o a A) (ib : AbcImage Q e o b B) (ic : AbcImage Q e o c C)
    (hs : rc_count Q e o s) (ht : rc_count Q e o t)
    (hu : rc_count Q e o u) (nu : ¬ SameRow Q u o)
    (first : AbcAcceptsImage Q e o a b A B C s u) (st : am_mul Q e o s t x) :
    ∃ v, rc_count Q e o v ∧ (¬ SameRow Q v o) ∧ AbcAcceptsImage Q e o a b A B C x v ∧
      ∀ d y, rc_count Q e o d → am_mul Q e o t d y →
        (CountDvd Q e o u y ↔ CountDvd Q e o v d) := by
  obtain ⟨v,hv,nv,test⟩ := abc_residual w hu nu ht
  refine ⟨v,hv,nv,?_,test⟩
  intro d hd
  obtain ⟨y,hy,td⟩ := cd_mul w ht hd
  exact (abc_accept_compose w point ia ib ic hs ht hd st td).trans
    ((first y hy).trans (test d y hd td))

#print axioms AbcAccept
#print axioms abc_accept_iff
#print axioms abc_accept_compose
#print axioms AbcAcceptsImage
#print axioms abc_accepts_image
#print axioms abc_accepts_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
