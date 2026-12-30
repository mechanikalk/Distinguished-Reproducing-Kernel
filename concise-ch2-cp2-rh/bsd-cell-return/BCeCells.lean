import BCeWide
import BCeScale
import BCeSeparate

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

/-- A common grid cell forces agreement of both rational coordinates
    throughout the box, before testing the cubic at either pair. -/
theorem bce_same (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hr : rc_count Q e o r) (wide : BCeWide Q e o r p)
    (left : BCeIn Q e o r x y) (right : BCeIn Q e o r u v)
    (one : BVCell Q e o p x y t) (other : BVCell Q e o p u v t) :
    SameRow Q x u ∧ SameRow Q y v := by
  obtain ⟨_,_,_,_,_,_,_,rr,_,_,_,_,_,qq,small⟩ := wide
  obtain ⟨d,_,_,hd,nd,dr,dx,dy,ar,br⟩ := left
  obtain ⟨g,_,_,hg,ng,gr,gu,gv,cr,lr⟩ := right
  obtain ⟨a,b,cell,_,_,xa,yb⟩ := one
  obtain ⟨c,l,cell',_,_,uc,vl⟩ := other
  obtain ⟨ca,lb⟩ := bq_cell_unique w hp.1 cell' cell am_refl
  exact ⟨bce_separate w hp hr rr qq small hd nd dr dx ar hg ng gr gu cr xa
    (bv_at_move w uc am_refl ca),bce_separate w hp hr rr qq small hd nd dr dy br
    hg ng gr gv lr yb (bv_at_move w vl am_refl lb)⟩

/-- No separate sign, size or equality assumption on the two sides
    of the cubic. Test the actual cell at this one prime. -/
theorem bce_hit (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (ar : Box Q e o A r) (br : Box Q e o B r)
    (hp : CountPrime Q e o p) (wide : BCeWide Q e o r p)
    (pair : BCeIn Q e o r x y) (cell : BVCell Q e o p x y t) :
    BUHit Q e o A B p t ↔ BUPoint Q e o A B x y := by
  have hA := be_integer w ar
  have hB := be_integer w br
  refine ⟨?_,fun pt => bv_hit w hA hB hp pt cell⟩
  intro hit
  obtain ⟨d,a,b,hd,nd,dr,dx,dy,xr,yr⟩ := pair
  have hx : ZRational Q e o x := ⟨d,a,hd,nd,be_integer w xr,dx⟩
  have hy : ZRational Q e o y := ⟨d,b,hd,nd,be_integer w yr,dy⟩
  obtain ⟨z,err,_⟩ := bu_clear w hA hB hx hy
  obtain ⟨_,q,s,j,k,T,_,rr,qs,sj,jk,kt,small,_⟩ := wide
  obtain ⟨l,hl,dd⟩ := cd_mul w hd hd
  obtain ⟨m,hm,dl⟩ := cd_mul w hd hl
  obtain ⟨u,du,_⟩ := am_total w (cd_axis w hm) z
  have nm := aq_live w dl nd (aq_live w dd nd nd)
  have bound := bce_scale w hd dr hr ar br dx dy xr yr err rr qs sj jk kt dd dl du
  have zo := bgd_lift w hA hB hp cell hit err hm nm du bound small
  obtain ⟨c,g,i,J,N,cube,ax,cg,ib,yy,nz⟩ := err
  exact ⟨hx,hy,c,g,i,J,N,cube,ax,cg,ib,yy,(ag_rows w am_refl zo am_refl).mp nz⟩

#print axioms bce_same
#print axioms bce_hit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
