import AbcSliceChoice
import AbcSliceMin
import AbcSliceFactor
import AbcSlicePower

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

variable {C G U V : X}

/-- At the given z compare the label j with G² on the scale s.
    The ordinary entries with j ≤ G² all pass when s = k+k. -/
def AbcSliceEntry (Q : X → X → Prop) (e o k l z G s a b j : X) : Prop :=
  AbcOutputSlice Q e o k l z a b j ∧
    ∃ y Y J H S Z, rpow_at Q e o z k y ∧ am_mul Q e o y y Y ∧ am_mul Q e o j Y J ∧
      am_mul Q e o G G H ∧ rpow_at Q e o z s S ∧ am_mul Q e o H S Z ∧ Within Q e o J Z

/-- For the same sum take the least of AB, AF and BF. This supplies
    recoverable inputs and a product p satisfying (jp)^h ≤ z^s. -/
theorem abc_slice_select (w : rw_marked Q e o f M D P)
    (kl : IntrinsicSum Q k e l) (ll : IntrinsicSum Q l l i) (ih : IntrinsicSum Q i e h)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e C)
    (rz : AbcRadical Q e o z G) (hit : AbcSliceEntry Q e o k l z G s a b j) :
    ∃ t x y U V p R Q' S c b',
      AbcSlicePair Q e o z G d a b t x y ∧ rc_count Q e o t ∧ Smaller Q e o t C ∧
      rc_count Q e o x ∧ (¬ SameRow Q x o) ∧ rc_count Q e o y ∧ (¬ SameRow Q y o) ∧
      Within Q e o x c ∧ Within Q e o y c ∧ rc_count Q e o U ∧ rc_count Q e o V ∧
      (∀ A, AbcRadical Q e o x A → Within Q e o A U) ∧
      (∀ A, AbcRadical Q e o y A → Within Q e o A V) ∧ am_mul Q e o U V p ∧
      am_mul Q e o j p R ∧ rpow_at Q e o R h Q' ∧ rpow_at Q e o z s S ∧
      Within Q e o Q' S ∧ rc_count Q e o c ∧ rpow_at Q e o z l b' ∧ Smaller Q e o c b' := by
  obtain ⟨⟨hj,nj,c,n,r,t,u,v,point,cz,jr,tl,ck,ex⟩,y,Y,J,H,S,Z,zk,yy,jY,GG,zs,HS,JZ⟩ := hit
  obtain ⟨hc,nc,_⟩ := abc_positive w point
  have hz := cz.1
  obtain ⟨b',_,zl,_⟩ := rpow_total w (cd_axis w hz) (rpow_count tl)
  obtain ⟨⟨A,B,E,T,R,X',y',g,ra,rb,rc,Ez,AB,_,jT,Rl,zky,xE,test⟩,height⟩ :=
    abc_output_height w point cz hj nj jr kl tl ck zl
  obtain ⟨F,hF,nF,GF,Fc⟩ := abc_slice_factor w hc nc hz rc Ez rz
  have nG : ¬ SameRow Q G o := fun Go =>
    nc ((am_zero w Ez).mpr (.inl ((am_zero w GF).mpr (.inl Go))))
  have hT := count_mul w ra.1 rb.1 AB
  obtain ⟨a',_,Tl,_⟩ := rpow_total w (cd_axis w hT) (rpow_count tl)
  obtain ⟨bF,hbF,ax⟩ := cd_mul w (abc_power_count w hT Tl) hF
  obtain ⟨r',_,xx⟩ := cd_mul w hbF hbF
  obtain ⟨u',_,AF⟩ := cd_mul w ra.1 hF
  obtain ⟨v',_,BF⟩ := cd_mul w rb.1 hF
  obtain ⟨p,q,which,ph,qt⟩ := abc_slice_min w ra.1 rb.1 hF AB AF BF (rpow_count ck)
    kl ll ih Tl ax xx
  obtain ⟨tag,x,y₀,U,V,pair,ht,tC,hx,nx,hy,ny,xc,yc,hU,hV,lx,ly,UV⟩ :=
    abc_slice_choice w point ra rb hF nF Fc GF Ez AB AF BF which two three
  have hp := count_mul w hU hV UV
  obtain ⟨L,hL,jp⟩ := cd_mul w hj hp
  obtain ⟨A',_,Lh,_⟩ := rpow_total w (cd_axis w hL) (rpow_count ph)
  refine ⟨tag,x,y₀,U,V,p,L,A',S,c,b',pair,ht,tC,hx,nx,hy,ny,xc,yc,hU,hV,lx,ly,UV,
    jp,Lh,zs,?_,hc,zl,height ex⟩
  obtain ⟨b₁,hb₁,nb₁,gb⟩ := test.mp ex
  have gy : Smaller Q e o g y := ⟨b₁,hb₁,nb₁,
    (ag_rows w am_refl am_refl (rpow_unique w zky zk)).mp gb⟩
  exact abc_slice_power w hj hT hF rz.1 nG hp (abc_power_count w hz zs) ll ih jT Rl GF
    xE gy (abc_power_count w hz zk) Tl ax xx ph qt jp Lh yy jY GG HS JZ

#print axioms AbcSliceEntry
#print axioms abc_slice_select
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
