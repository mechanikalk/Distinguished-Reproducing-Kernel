import RHWedgeEnergy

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

/-- Compact comparison of a point with its coordinate mirror. The
    relation includes the witnesses. It imposes no condition on q. -/
def MirrorReading (Q : X → X → Prop) (e o f a b c q : X) : Prop :=
  ∃ i j k x y t, hp_conjugate Q e o (a,b,c) (i,j,k) ∧
    hp_coords Q e o f (a,b,c) x ∧ hp_coords Q e o f (i,j,k) y ∧
    hs_read Q e o true a x i y q t

theorem mirror_exists (w : rw_marked Q e o f M D P)
    (ra : Aligned Q e a) (na : ¬ SameRow Q a o) (rb : Aligned Q e b) (rc : Aligned Q e c) :
    ∃ q, MirrorReading Q e o f a b c q := by
  obtain ⟨i,j,k,x,y,q,t,star,ax,iy,_,read⟩ := mirror_point w ra na rb rc
  exact ⟨q,i,j,k,x,y,t,star,ax,iy,read⟩

theorem mirror_exact (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (na : ¬ SameRow Q a o) (h : MirrorReading Q e o f a b c q) :
    (q = o ↔ SymmetricRead Q K L b a ∧ SymmetricRead Q K L c a) ∧
    ∃ i j k x y d n s, hp_conjugate Q e o (a,b,c) (i,j,k) ∧ hp_coords Q e o f (a,b,c) x ∧
      hp_coords Q e o f (i,j,k) y ∧ hs_mirror Q e o f (a,x) (i,y) ∧
      hs_pair Q e o true a x a x d ∧ hs_pair Q e o true i y i y d ∧
      am_mul Q e o d d n ∧ ¬ SameRow Q n o ∧ am_mul Q e o q n s ∧
      WedgeEnergy Q e o (a,b,c) (i,j,k) s ∧
      (GramCross Q e o true (a,x) (i,y) (i,y) (a,x) e ↔ q = o) ∧
      ∀ sign, SamePolar Q e o sign a x i y ↔ q = o := by
  obtain ⟨i,j,k,x,y,t,star,ax,iy,read⟩ := h
  have mir : hs_mirror Q e o f (a,x) (i,y) := ⟨b,c,j,k,ax,iy,star⟩
  obtain ⟨d,n,s,aa,ii,dd,nn,qn,sum⟩ := mirror_energy w ax iy mir read
  obtain ⟨unit,eq,cols⟩ := mirror_ray w pin k' l' na star ax iy read
  exact ⟨eq,i,j,k,x,y,d,n,s,star,ax,iy,mir,aa,ii,dd,nn,qn,sum,unit,cols⟩

/-- Two choices of coordinates, conjugates and measured outputs
    give the same quadrance even across a nonzero common change of scale. -/
theorem mirror_value (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (nl : ¬ SameRow Q l o) (mul : hp_smul Q e o l (a,b,c) (a',b',c'))
    (one : MirrorReading Q e o f a b c q) (two : MirrorReading Q e o f a' b' c' r) : q = r := by
  obtain ⟨i,j,k,x,y,t,ac,ax,cy,read⟩ := one
  obtain ⟨_,_,_,_,_,_,bd,bu,ev,other⟩ := two
  have eq := (mirror_rescale w nl mul ac bd ax bu cy ev).mp read
  exact pin (rw_exact pin (am_star_axis w (hs_laws w other).2.1)) (hs_read_unique w eq other).1

#print axioms MirrorReading
#print axioms mirror_exists
#print axioms mirror_exact
#print axioms mirror_value
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
