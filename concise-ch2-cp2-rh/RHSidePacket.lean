import RHJoins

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

/-- Four given point readings compute the mixed exterior determinant.
    There is no nondegeneracy requirement at this stage. -/
theorem side_minor_iff (w : rw_marked Q e o f M D P)
    (ac : hs_pair Q e o sign a x c u i) (ad : hs_pair Q e o sign a x d v j)
    (bc : hs_pair Q e o sign b y c u k) (bd : hs_pair Q e o sign b y d v l) :
    hp_exterior Q e o sign a x b y c u d v r ↔ hp_minor Q e o i j k l r := by
  refine ⟨?_,fun det => ⟨i,j,k,l,ac,ad,bc,bd,det⟩⟩
  rintro ⟨_,_,_,_,ac',ad',bc',bd',p,q,il,jk,sum⟩
  exact ⟨p,q,am_move w il (hs_unique w ac' ac) (hs_unique w bd' bd) am_refl,
    am_move w jk (hs_unique w ad' ad) (hs_unique w bc' bc) am_refl,sum⟩

theorem side_self (w : rw_marked Q e o f M D P)
    (aa : hs_pair Q e o sign a x a x i) (ab : hs_pair Q e o sign a x b y j)
    (bb : hs_pair Q e o sign b y b y k) :
    ∃ l r, am_star Q e o j l ∧ hp_minor Q e o i j l k r ∧
      hp_exterior Q e o sign a x b y a x b y r := by
  obtain ⟨l,_,jl,_⟩ := am_star_total w (hs_axis w ab)
  obtain ⟨r,det⟩ := hp_minor_total w (hs_axis w aa) (hs_axis w ab) l k
  exact ⟨l,r,jl,det,(side_minor_iff w aa ab (hs_swap w ab jl) bb).mpr det⟩

/-- i,j are the two self-determinants, k is the mixed determinant,
    and the modulus t satisfies t (i j) = k k* on its exact domain. -/
def SideRatio (Q : X → X → Prop) (e o : X) (sign : Bool) (a x b y c u d v i j k : X) :=
  ∃ l m n, am_star Q e o k l ∧ am_mul Q e o k l m ∧ am_mul Q e o i j n ∧
    am_star Q e o n n ∧
    ((∃ q t, hp_line Q e o sign a x b y c u d v q t) ↔ ¬ SameRow Q i o ∧ ¬ SameRow Q j o) ∧
    ∀ q t, hp_line Q e o sign a x b y c u d v q t ↔
      ¬ SameRow Q n o ∧ am_mul Q e o t n m ∧ IntrinsicSum Q q t e

theorem side_ratio (w : rw_marked Q e o f M D P)
    (left : hp_exterior Q e o sign a x b y a x b y i)
    (right : hp_exterior Q e o sign c u d v c u d v j)
    (mixed : hp_exterior Q e o sign a x b y c u d v k) :
    SideRatio Q e o sign a x b y c u d v i j k := by
  have packet := mixed
  obtain ⟨_,_,_,_,ac,_,_,bd,_⟩ := packet
  obtain ⟨_,_,ax⟩ := hp_resolve w (hs_args w ac).1 x
  obtain ⟨_,_,by'⟩ := hp_resolve w (hs_args w bd).1 y
  obtain ⟨_,_,cu⟩ := hp_resolve w (hs_args w ac).2 u
  obtain ⟨_,_,dv⟩ := hp_resolve w (hs_args w bd).2 v
  obtain ⟨_,_,ab⟩ := hp_polar_total w sign ax by'
  obtain ⟨_,_,cd⟩ := hp_polar_total w sign cu dv
  have aa := (hp_norm w ab).mp left
  have cc := (hp_norm w cd).mp right
  have ca := (hp_lagrange w ab cd).mp mixed
  obtain ⟨l,_,kl,_⟩ := am_star_total w (hs_axis w ca)
  have rev := hs_swap w ca kl
  obtain ⟨m,km,_⟩ := am_total w (hs_axis w ca) l
  obtain ⟨n,ij,_⟩ := am_total w (hs_axis w aa) j
  have rn := am_closed w ij (hs_axis w cc)
  refine ⟨l,m,n,kl,km,ij,ac_star_product w (hs_adjoint w aa aa) (hs_adjoint w cc cc) ij ij,?_,?_⟩
  · apply (hp_line_domain w ab cd).trans
    have le := (hs_zero w aa).trans (hp_norm w ab).symm
    have re := (hs_zero w cc).trans (hp_norm w cd).symm
    exact ⟨fun h => ⟨fun z => h.1 (le.mp z),fun z => h.2 (re.mp z)⟩,
      fun h => ⟨fun z => h.1 (le.mpr z),fun z => h.2 (re.mpr z)⟩⟩
  intro q t
  refine ⟨?_,?_⟩
  · intro h
    obtain ⟨_,_,_,_,_,_,aa',cc',rev',ca',prod,num,nz,div,sum⟩ := (hp_line_iff w ab cd).mp h
    have dn := am_congr w prod ij (hs_unique w aa' aa) (hs_unique w cc' cc)
    have nm := am_congr w num (aq_comm w km (hs_axis w rev)) (hs_unique w rev' rev) (hs_unique w ca' ca)
    have eq := (hs_div_exact w (am_closed w prod (hs_axis w cc')) nz).mp div
    exact ⟨fun no => nz (am_trans dn no),am_move w eq am_refl dn nm,sum⟩
  rintro ⟨nz,prod,sum⟩
  exact (hp_line_iff w ab cd).mpr ⟨i,j,l,k,n,m,aa,cc,rev,ca,ij,aq_comm w km (hs_axis w rev),
    nz,(hs_div_exact w rn nz).mpr prod,sum⟩

/-- For consecutive sides the mixed minor is h12 h23 − h13 h22. -/
theorem side_vertex (w : rw_marked Q e o f M D P)
    (aa : hs_pair Q e o sign a x a x i) (ab : hs_pair Q e o sign a x b y j)
    (bb : hs_pair Q e o sign b y b y k) (bc : hs_pair Q e o sign b y c z l)
    (cc : hs_pair Q e o sign c z c z m) (ac : hs_pair Q e o sign a x c z n) :
    ∃ p r s u v, am_star Q e o j p ∧ hp_minor Q e o i j p k r ∧
      am_star Q e o l s ∧ hp_minor Q e o k l s m u ∧ hp_minor Q e o j n k l v ∧
      SideRatio Q e o sign a x b y b y c z r u v := by
  obtain ⟨p,r,jp,first,left⟩ := side_self w aa ab bb
  obtain ⟨s,u,ls,second,right⟩ := side_self w bb bc cc
  obtain ⟨v,det⟩ := hp_minor_total w (hs_axis w ab) (hs_axis w ac) k l
  exact ⟨p,r,s,u,v,jp,first,ls,second,det,
    side_ratio w left right ((side_minor_iff w ab ac bb bc).mpr det)⟩

variable {R : (X × X) → (X × X) → Prop} {a' b' c' d' x' y' u' v' : X}

theorem side_motion (law : hs_preserves Q e o sign R)
    (ax : R (a,x) (a',x')) (by' : R (b,y) (b',y')) (cu : R (c,u) (c',u')) (dv : R (d,v) (d',v')) :
    hp_exterior Q e o sign a x b y c u d v r ↔
      hp_exterior Q e o sign a' x' b' y' c' u' d' v' r := by
  constructor
  · rintro ⟨i,j,k,l,ac,ad,bc,bd,det⟩
    exact ⟨i,j,k,l,(law ax cu i).mp ac,(law ax dv j).mp ad,(law by' cu k).mp bc,
      (law by' dv l).mp bd,det⟩
  rintro ⟨i,j,k,l,ac,ad,bc,bd,det⟩
  exact ⟨i,j,k,l,(law ax cu i).mpr ac,(law ax dv j).mpr ad,(law by' cu k).mpr bc,
    (law by' dv l).mpr bd,det⟩

theorem side_line_motion (law : hs_preserves Q e o sign R)
    (ax : R (a,x) (a',x')) (by' : R (b,y) (b',y')) (cu : R (c,u) (c',u')) (dv : R (d,v) (d',v')) :
    hp_line Q e o sign a x b y c u d v q t ↔ hp_line Q e o sign a' x' b' y' c' u' d' v' q t := by
  constructor
  · rintro ⟨i,j,k,l,m,n,aa,cc,ac,ca,rest⟩
    exact ⟨i,j,k,l,m,n,(side_motion law ax by' ax by').mp aa,(side_motion law cu dv cu dv).mp cc,
      (side_motion law ax by' cu dv).mp ac,(side_motion law cu dv ax by').mp ca,rest⟩
  rintro ⟨i,j,k,l,m,n,aa,cc,ac,ca,rest⟩
  exact ⟨i,j,k,l,m,n,(side_motion law ax by' ax by').mpr aa,(side_motion law cu dv cu dv).mpr cc,
    (side_motion law ax by' cu dv).mpr ac,(side_motion law cu dv ax by').mpr ca,rest⟩

#print axioms side_minor_iff
#print axioms side_self
#print axioms side_ratio
#print axioms side_vertex
#print axioms side_motion
#print axioms side_line_motion
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
