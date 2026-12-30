import BSClasses
import BSEquivalence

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
variable {K L : X → X → X → Prop}


variable {g h A B C D' E F G H J R S T U V W Y Z : X}

/-- Two points are compared solely by incidence. On a common
    vertical either sign is allowed. Otherwise test the residual
    abscissa of their chord against all rational tangents. -/
def BSRelated (Q : X → X → Prop) (e o n c x U y V : X) : Prop :=
  SameRow Q x y ∨ ∃ m d z, BPLineAt Q e o n m d x U ∧ BPLineAt Q e o n m d y V ∧
    BPThird Q e o n c m d x y z ∧ BPFromContact Q e o c z

def BSChords (Q : X → X → Prop) (e o a n q c : X) : Prop :=
  ∀ x U y V m d, ZRational Q e o x → ZRational Q e o U → FibrePoint Q e o c x U →
    ZRational Q e o y → ZRational Q e o V → FibrePoint Q e o c y V →
    ZRational Q e o m → ZRational Q e o d →
    BPLineAt Q e o n m d x U → BPLineAt Q e o n m d y V →
    (¬ SameRow Q x y ∨ BPContact Q e o m x U) →
    ∃ z, ZRational Q e o z ∧ BPThird Q e o n c m d x y z ∧ BSLine Q e o a q c m d x y z

theorem bs_chords (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (curve : BSDCubic Q e o K L i p n c)
    (aa : am_mul Q e o a a s) (rs : ZRational Q e o s)
    (na : ¬ ZRational Q e o a) (qs : IntrinsicSum Q q s o)
    (point : BSPoint Q e o K L i p c a) : BSChords Q e o a n q c := by
  intro x U y V m d rx rU pt ry rV other rm rd first last test
  obtain ⟨z,rz,third,all⟩ := bs_meet w kc lc hi hp pn two en curve rm rd rx ry
    first pt ⟨V,last,other⟩ test
  obtain ⟨_,_,_,_,_,_,xX,yY,zZ,xy,lz,line,hw,sq⟩ := all a s aa qs
  exact ⟨z,rz,third,bs_cycle w aa rs na point rx rU pt ry rV other rz third xX yY zZ
    xy lz line hw sq⟩

theorem bs_move_contact (w : rw_marked Q e o f M D P)
    (contact : BPFromContact Q e o c x) (same : SameRow Q x y) : BPFromContact Q e o c y := by
  obtain ⟨_,_,_,_,_,ru,rv,pt,hit,add,sum,mm⟩ := contact
  exact ⟨_,_,_,_,_,ru,rv,pt,hit,add,(ag_rows w am_refl same am_refl).mp sum,mm⟩

/-- No rationality or uniqueness is assumed for a competing line. -/
theorem bs_related (w : rw_marked Q e o f M D P)
    (rn : ZRational Q e o n) (eqv : BSEquivalence Q e o a)
    (law : BSChords Q e o a n q c)
    (rx : ZRational Q e o x) (rU : ZRational Q e o U) (pt : FibrePoint Q e o c x U)
    (ry : ZRational Q e o y) (rV : ZRational Q e o V) (other : FibrePoint Q e o c y V) :
    BSAgree Q e o a x y ↔ BSRelated Q e o n c x U y V := by
  rcases hs_row_cases w x y with eq|diff
  · exact ⟨fun _ => .inl eq,fun _ => eqv.1 x y rx eq⟩
  obtain ⟨m,d,rm,rd,first,last,uniq⟩ := bp_slope w rn rx rU ry rV diff
  obtain ⟨z,_,third,_,pair,_⟩ := law x U y V m d rx rU pt ry rV other rm rd first last (.inl diff)
  constructor
  · exact fun same => .inr ⟨m,d,z,first,last,third,pair.mp same⟩
  intro read
  obtain ⟨M',D',Z,left,right,competing,hit⟩ := read.resolve_left diff
  obtain ⟨mm,_⟩ := uniq M' D' left right
  obtain ⟨_,_,xy,lz,sq⟩ := third.1
  obtain ⟨_,_,xy',lz',sq'⟩ := competing.1
  have zz := (an_group w).cancel ((ag_rows w ((an_group w).single xy' xy) am_refl am_refl).mp lz')
    lz (am_congr w sq' sq (am_rev mm) (am_rev mm))
  exact pair.mpr (bs_move_contact w hit zz)

#print axioms BSRelated
#print axioms BSChords
#print axioms bs_chords
#print axioms bs_move_contact
#print axioms bs_related
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
