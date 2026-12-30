import AbcParcelWindow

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

variable {Y Z W U V K L H : X}

/-- Test all coprime sums with the specified prime support and
    height interval, independently of any power comparison. -/
def AbcParcelSum (Q : X → X → Prop) (e o s Y Z a b : X) : Prop :=
  AbcSmooth Q e o s a ∧ AbcSmooth Q e o s b ∧ CountCoprime Q e o a b ∧
    ∃ c, IntrinsicSum Q a b c ∧ AbcSmooth Q e o s c ∧ Within Q e o Y c ∧ Within Q e o c Z

/-- Common index rows recover both summands in their original order. -/
def AbcParcelTable (Q : X → X → Prop) (e o s Y Z H : X) : Prop :=
  ∃ R : X → X → X → Prop,
    (∀ a b, AbcParcelSum Q e o s Y Z a b → ∃ i, rc_count Q e o i ∧ Smaller Q e o i H ∧ R a b i) ∧
    ∀ a b u v i j, R a b i → R u v j → SameRow Q i j → SameRow Q a u ∧ SameRow Q b v

/-- A code for one leg recovers only a divisor. Three such codes
    for the same sum recover the original pair by cross divisibility. -/
theorem abc_parcel_table (w : rw_marked Q e o f M D P)
    (hs : rc_count Q e o s) (rad : AbcRadical Q e o s r)
    (hW : rc_count Q e o W) (WW : am_mul Q e o W W U)
    (UW : am_mul Q e o U W V) (VY : Within Q e o V Y)
    (hK : rc_count Q e o K) (KK : am_mul Q e o K K L) (KL : am_mul Q e o K L H)
    (data : AbcParcelCover Q e o r Z W K) : AbcParcelTable Q e o s Y Z H := by
  obtain ⟨S,⟨R,codes,decode⟩,cover⟩ := data
  have supply {x : X} (sx : AbcSmooth Q e o s x) (xZ : Within Q e o x Z) :
      ∃ u i, AbcParcelFactor Q e o W u x ∧ R u i ∧ rc_count Q e o i ∧ Smaller Q e o i K := by
    have rx : AbcSmooth Q e o r x := ⟨sx.1,sx.2.1,fun p hp px =>
      (rad.2 r rad.1).mp (cd_self w rad.1) p hp.1 hp.2.1
        ((count_image_prime w hp.1 hp.2.1).mp hp) (sx.2.2 p hp px)⟩
    obtain ⟨u,su,ux⟩ := cover x rx xZ
    obtain ⟨i,hi,iK,ui⟩ := codes u su
    exact ⟨u,i,ux,ui,hi,iK⟩
  refine ⟨fun a b h => ∃ c n f' x y z i j k l, AbcPoint Q e o a b c n f' ∧
    Within Q e o Y c ∧ AbcParcelFactor Q e o W x a ∧ AbcParcelFactor Q e o W y b ∧
    AbcParcelFactor Q e o W z c ∧ R x i ∧ R y j ∧ R z k ∧
    CountDivision Q e o K l i j ∧ CountDivision Q e o K h l k,?_,?_⟩
  · rintro a b ⟨sa,sb,cop,c,sum,sc,Yc,cZ⟩
    obtain ⟨n,f',point,_⟩ := abc_smooth_point w hs sa sb cop sum sc
    obtain ⟨x,i,xa,xi,hi,iK⟩ := supply sa (within_trans w ⟨b,sb.1,sum⟩ cZ)
    obtain ⟨y,j,yb,yj,hj,jK⟩ := supply sb (within_trans w ⟨a,sa.1,an_swap w sum⟩ cZ)
    obtain ⟨z,k,zc,zk,hk,kK⟩ := supply sc cZ
    obtain ⟨l,hl,ij,lL⟩ := abc_append w hK hi hj iK jK KK
    obtain ⟨h,hh,lk,hH⟩ := abc_append w hK hl hk lL kK KL
    exact ⟨h,hh,hH,c,n,f',x,y,z,i,j,k,l,point,Yc,xa,yb,zc,xi,yj,zk,ij,lk⟩
  rintro a b u v h g ⟨c,n,f',x,y,z,i,j,k,l,left,Yc,xa,yb,zc,xi,yj,zk,ij,lk⟩
    ⟨C,N,F,A,B,D',I,J,O,G,right,_,Au,Bv,DC,AI,BJ,DO',IJ,GO⟩ hg
  obtain ⟨lG,kO⟩ := abc_decode w hK lk GO hg
  obtain ⟨iI,jJ⟩ := abc_decode w hK ij IJ lG
  obtain ⟨au,bv,_⟩ := abc_parcel_cross w left right hW WW UW (within_trans w VY Yc)
    xa yb zc (abc_parcel_factor_move w Au (am_rev (decode x A i I xi AI iI)))
    (abc_parcel_factor_move w Bv (am_rev (decode y B j J yj BJ jJ)))
    (abc_parcel_factor_move w DC (am_rev (decode z D' k O zk DO' kO)))
  exact ⟨au,bv⟩

#print axioms AbcParcelSum
#print axioms AbcParcelTable
#print axioms abc_parcel_table
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
