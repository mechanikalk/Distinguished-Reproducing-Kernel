import BMdOnes2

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

/-- Removing one further prime controls its entire column by the
    same smaller endpoint. The second division charges its loss to
    the first prefix without any choice of a new clearing. -/
theorem bmd_ones (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hp : CountPrime Q e o p) (pt : am_mul Q e o p t g) (miss : ¬ CountDvd Q e o p t)
    (hl : rc_count Q e o l) (hx : rc_count Q e o x) (cover : BACovers Q e o x l)
    (left : BOScan Q e o (BNpPart Q e o (BSpRough Q e o t (BAOnes Q e)) l) o x u)
    (right : BOScan Q e o (BNpPart Q e o (BSpRough Q e o g (BAOnes Q e)) l) o x v) :
    ∃ y b c a m n i j k, rc_count Q e o y ∧ am_mul Q e o p y a ∧ Within Q e o a x ∧
      Within Q e o y x ∧ BOScan Q e o (BNpPart Q e o (BSpRough Q e o t (BAOnes Q e)) l) o y b ∧
      BOScan Q e o (BNpPart Q e o (BSpRough Q e o g (BAOnes Q e)) l) o y c ∧
      Within Q e o b u ∧ Within Q e o c b ∧ am_mul Q e o p v m ∧ am_mul Q e o p u n ∧
      IntrinsicSum Q m b n ∧ am_mul Q e o p b i ∧ am_mul Q e o p c j ∧
      IntrinsicSum Q j b k ∧ Within Q e o i k := by
  obtain ⟨y,b,a,m,n,hy,py,ax,yx,old,bu,pv,pu,mb⟩ :=
    bmd_ones_floor w ht nt hp pt miss hl hx cover left right
  have src := bnp_part w (bsp_rough_data w (ba_ones w) ht nt) hl
  have out := bnp_part w (bsp_rough_data w (ba_ones w)
    (count_mul w hp.1 ht pt) (aq_live w pt hp.2.1 nt)) hl
  obtain ⟨c,new⟩ := bo_exists w out (rc_null am_refl) hy
  have short : BACovers Q e o y l := fun d hd nd dy => cover d hd nd (within_trans w dy yx)
  obtain ⟨r,d,_,j,i,hr,_,_,ry,part,db,pc,pb,jd⟩ :=
    bmd_ones_floor w ht nt hp pt miss hl hy short old new
  have hd := (bsz_flat_mono w src (fun _ _ _ _ hit => bnp_count w hit) hr hy ry part old).1
  have hb := (bsz_flat_mono w src (fun _ _ _ _ hit => bnp_count w hit) hy hy (bo_inside w) old old).1
  have hc := (bsz_flat_mono w out (fun _ _ _ _ hit => bnp_count w hit) hy hy (bo_inside w) new new).1
  have cb := be_order w hp.1 hp.2.1 hc hb pc pb ⟨d,hd,jd⟩
  obtain ⟨k,jb⟩ := (an_group w).reversible.toProbeSum.total j b
  exact ⟨y,b,c,a,m,n,i,j,k,hy,py,ax,yx,old,new,bu,cb,pv,pu,mb,pb,pc,jb,
    bds_harmonic_add w (bo_inside w) db jd jb⟩

#print axioms bmd_ones
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
