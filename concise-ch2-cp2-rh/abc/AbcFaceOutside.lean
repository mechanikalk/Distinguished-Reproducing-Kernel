import AbcFaceGrowth
import AbcFacePower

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

/-- In the family supported on three at the sum, every positive
    gap admitted at r² exceeds r as soon as 3²r is below the sum. -/
theorem abc_face_gap (w : rw_marked Q e o f M D P) {A B C : X → Prop}
    (point : AbcPoint Q e o e b c n r)
    (ia : AbcImage Q e o e A) (ib : AbcImage Q e o b B) (ic : AbcImage Q e o c C)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (support : ∀ p, CountPrime Q e o p → CountDvd Q e o p c → CountDvd Q e o p t)
    (tt : am_mul Q e o t t u) (ur : am_mul Q e o u r y) (yc : Smaller Q e o y c)
    (rr : am_mul Q e o r r v)
    (hg : rc_count Q e o g) (ng : ¬ SameRow Q g o)
    (accept : AbcAccept Q e o e b A B C v g) : Smaller Q e o r g := by
  obtain ⟨hc,_,_,_,hr,_⟩ := abc_positive w point
  have hu := count_mul w ht ht tt
  have hv := count_mul w hr hr rr
  obtain ⟨z,_,vg⟩ := cd_mul w hv hg
  obtain ⟨h,_,ug⟩ := cd_mul w hu hg
  obtain ⟨a,eb,ac⟩ := point.2.2.2.2.2.2.1
  have cn : CountDvd Q e o c n :=
    ⟨a,count_mul w point.1 point.2.1 eb,aq_comm w ac (cd_axis w hc)⟩
  have nz := (abc_accept_iff w point ia ib ic hv hg vg).mp accept
  have ch := abc_face_divisor w point ht support hg rr vg tt ug (cd_trans w cn nz)
  have bound := divisor_within w hc (aq_live w ug (aq_live w tt nt nt) ng) ch
  exact (abc_order w hg hr).resolve_left fun gr =>
    read_no_back w yc (within_trans w bound (abc_mul_mono w hu hr (abc_within_self w u) gr ug ur))

/-- One triple for each requested linear multiplier. Its radical
    eventually admits the unit gap, but the full family of tests at
    r²q misses a small gap at every index at least two. -/
def AbcFaceLaws (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ l, rc_count Q e o l → ∃ d t b c n r z v,
    IntrinsicSum Q e e d ∧ IntrinsicSum Q d e t ∧
    AbcPoint Q e o e b c n r ∧ am_mul Q e o l r z ∧ Smaller Q e o z c ∧
    (∀ p, CountPrime Q e o p → CountDvd Q e o p c → CountDvd Q e o p t) ∧
    am_mul Q e o r r v ∧
    ∀ A B C, AbcImage Q e o e A → AbcImage Q e o b B → AbcImage Q e o c C →
      AbcReaches Q e o e b A B C r ∧
      (∀ g, rc_count Q e o g → (¬ SameRow Q g o) →
        AbcAccept Q e o e b A B C v g → Smaller Q e o r g) ∧
      ∀ k, rc_count Q e o k → Within Q e o d k → AbcOutsideAt Q e o e b A B C k v

theorem abc_face_test (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (point : AbcPoint Q e o e b c n r)
    (support : ∀ p, CountPrime Q e o p → CountDvd Q e o p c → CountDvd Q e o p t)
    (tt : am_mul Q e o t t u) (ur : am_mul Q e o u r y)
    (yc : Smaller Q e o y c) (rr : am_mul Q e o r r v) :
    ∀ A B C, AbcImage Q e o e A → AbcImage Q e o b B → AbcImage Q e o c C →
      AbcReaches Q e o e b A B C r ∧
      (∀ g, rc_count Q e o g → (¬ SameRow Q g o) →
        AbcAccept Q e o e b A B C v g → Smaller Q e o r g) ∧
      ∀ k, rc_count Q e o k → Within Q e o d k → AbcOutsideAt Q e o e b A B C k v := by
  obtain ⟨_,_,_,_,hr,nr,_⟩ := abc_positive w point
  have hv := count_mul w hr hr rr
  intro A B C ia ib ic
  have hd := rc_succ (count_one w) two
  have gap := fun {g : X} => abc_face_gap (g := g) w point ia ib ic
    (rc_succ hd three) (roc_live w hd three) support tt ur yc rr
  refine ⟨(abc_reaches_iff w point ia ib ic hr).mpr (cd_self w hr),fun _ => gap,?_⟩
  intro k hk dk q m x hq nq qm mv vq g hg ng accept
  have qr := abc_face_power w two hr nr rr hk dk hq nq qm mv
  obtain ⟨h,hh,qg⟩ := cd_mul w hq hg
  have rh := gap hh (aq_live w qg nq ng)
    ((abc_accept_compose w point ia ib ic hv hq hg vq qg).mp accept)
  left
  refine (abc_order w hg (count_one w)).resolve_left ?_
  intro ge
  have hq' := abc_mul_mono w hq (count_one w) (abc_within_self w q) ge qg
    (am_one_right w (cd_axis w hq))
  exact read_no_back w rh (within_trans w hq' qr)

theorem abc_face_laws (w : rw_marked Q e o f M D P) : AbcFaceLaws Q e o := by
  intro l hl
  obtain ⟨d,t,b,c,n,r,z,u,y,two,three,point,lr,zc,tt,ur,yc,support⟩ := abc_face_growth w hl
  obtain ⟨_,_,_,_,hr,_⟩ := abc_positive w point
  obtain ⟨v,_,rr⟩ := cd_mul w hr hr
  exact ⟨d,t,b,c,n,r,z,v,two,three,point,lr,zc,support,rr,
    abc_face_test w two three point support tt ur yc rr⟩

#print axioms abc_face_gap
#print axioms AbcFaceLaws
#print axioms abc_face_test
#print axioms abc_face_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
