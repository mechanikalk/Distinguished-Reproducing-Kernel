import RHMirrorRay
import RHNorm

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
variable {sign : Bool}
variable {A B C E F G H I J N S T U V W Y Z : X × X × X}

variable {ν : (X × X × X) → (X × X × X) → (X × X × X) → X → Prop}
variable {A' B' C' E' F' G' : X × X × X} {a' b' c' d' i' j' k' l' : X}

/-- The three terms are squared norms of the three actual two by two
    minors. The denominator is kept separate from the sum. -/
def WedgeEnergy (Q : X → X → Prop) (e o : X) (A B : X × X × X) (s : X) :=
  ∃ C i j k l, hp_wedge Q e o A B C ∧
    NormAt Q e o C.1 i ∧ NormAt Q e o C.2.1 j ∧ NormAt Q e o C.2.2 k ∧
    IntrinsicSum Q j k l ∧ IntrinsicSum Q i l s

theorem exterior_energy (w : rw_marked Q e o f M D P)
    (ax : hp_coords Q e o f A x) (by' : hp_coords Q e o f B y)
    (ext : hp_exterior Q e o true A.1 x B.1 y A.1 x B.1 y s) :
    WedgeEnergy Q e o A B s := by
  obtain ⟨T,p,pol⟩ := hp_polar_total w true ax by'
  have self := (hp_norm w pol).mp ext
  obtain ⟨_,_,tp,C,ab,ct⟩ := pol
  have hc := hp_wedge_axes w by'.1 ab
  obtain ⟨i,j,k,l,ai,bj,ck,sum,tot⟩ := hp_dot_swap w hc (hp_read_dot w tp tp ct self)
  obtain ⟨_,_,aa,bb,cc,bi,cj⟩ := ct
  exact ⟨C,i,j,k,l,ab,⟨_,aa,ai⟩,⟨_,am_star_move w bb am_refl bi,bj⟩,
    ⟨_,am_star_move w cc am_refl cj,ck⟩,sum,tot⟩

theorem mirror_energy (w : rw_marked Q e o f M D P)
    (ax : hp_coords Q e o f A x) (by' : hp_coords Q e o f B y)
    (mir : hs_mirror Q e o f (A.1,x) (B.1,y)) (read : hs_read Q e o true A.1 x B.1 y q t) :
    ∃ d n s, hs_pair Q e o true A.1 x A.1 x d ∧ hs_pair Q e o true B.1 y B.1 y d ∧
      am_mul Q e o d d n ∧ ¬ SameRow Q n o ∧ am_mul Q e o q n s ∧ WedgeEnergy Q e o A B s := by
  have rq := am_star_axis w (hs_laws w read).2.1
  obtain ⟨i,j,c,d,n,m,xx,yy,xy,yx,ij,cd,nn,div,qt⟩ := read
  have same := (hs_mirror_law w true mir mir i).mp xx
  have ii := am_move w ij am_refl (hs_unique w yy same) am_refl
  obtain ⟨s,qn,_⟩ := am_total w rq n
  have tn := (hs_div_exact w (am_closed w ij (hs_axis w yy)) nn).mp div
  exact ⟨i,n,s,xx,same,ii,nn,qn,exterior_energy w ax by'
    ⟨i,c,d,j,xx,xy,yx,yy,n,m,ij,cd,ad_right w (an_group w) (an_swap w qt) tn qn am_one_left⟩⟩

#print axioms WedgeEnergy
#print axioms exterior_energy
#print axioms mirror_energy
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
