import BExWindow
import BExSign
import BExBack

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
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- A nonzero cleared mass within three steps. Its sign and a usable
    magnification are fixed before testing any power. All readings
    use the original row G. -/
def BExAt (Q : X → X → Prop) (e o : X) (G : X → X → Prop) (d : X) : Prop :=
  ∃ r m v p q y u j x z, rc_count Q e o r ∧ Within Q e o r d ∧
    (∀ i a b, IntrinsicSum Q r e i → IntrinsicSum Q i e a →
      IntrinsicSum Q a e b → Within Q e o d b) ∧
    rc_count Q e o m ∧ ¬ SameRow Q m o ∧ BCnCovers Q e o r m ∧
    BOScan Q e o (BCnPart Q e o G m) o r v ∧ ¬ SameRow Q v o ∧
    IntrinsicSum Q e e p ∧ IntrinsicSum Q p p q ∧ am_mul Q e o q m y ∧
    IntrinsicSum Q y y u ∧ Whole Q e o j ∧
    (SameRow Q j e ∨ IntrinsicSum Q e j o ∨ Box Q e o x u) ∧
    am_mul Q e o j v x ∧ IntrinsicSum Q x y z ∧ Within Q e o z o ∧
    (∀ i, ¬ SameRow Q i o → BOFades Q e o G i →
      ∀ l k b g c a, rc_count Q e o l → IntrinsicSum Q l e k → IntrinsicSum Q l k b →
        rpow_at Q e o k k g → rc_count Q e o c → am_mul Q e o g c a → Within Q e o a r →
        BExHit Q e o G r j c k b)

theorem bex_at (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (da : G d a) (na : ¬ SameRow Q a o) :
    BExAt Q e o G d := by
  obtain ⟨r,m,v,hr,rd,near,hm,nm,cover,mass,nv⟩ := bex_window w data hd nd da na
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨p,two⟩ := plus e e
  obtain ⟨q,four⟩ := plus p p
  have hp := rc_succ (count_one w) two
  obtain ⟨y,_,fm⟩ := cd_mul w (count_add w hp hp four) hm
  obtain ⟨u,yy⟩ := plus y y
  obtain ⟨j,x,z,hj,sign,jv,xy,low⟩ := bex_sign w data hm nm mass nv two four fm yy
  exact ⟨r,m,v,p,q,y,u,j,x,z,hr,rd,near,hm,nm,cover,mass,nv,two,four,fm,yy,hj,sign,jv,xy,low,
    fun _ ni fade => bex_follow w data (bex_later w data ni fade) hr hm nm mass hj jv two four fm xy low⟩

#print axioms BExAt
#print axioms bex_at
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
