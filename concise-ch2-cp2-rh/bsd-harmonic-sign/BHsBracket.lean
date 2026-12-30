import BCeReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- Start the square bands at twice s². A single power x of two
    then gives both endpoints, twice (s x)² and twice (t x)². -/
theorem bhs_bracket (w : rw_marked Q e o f M D P)
    (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o) (ss : IntrinsicSum Q s s t)
    (hn : rc_count Q e o n) (sq : am_mul Q e o s s a) (aa : IntrinsicSum Q a a b)
    (bn : Within Q e o b n) :
    ∃ x i m q j u N, rc_count Q e o x ∧ ¬ SameRow Q x o ∧
      am_mul Q e o s x i ∧ am_mul Q e o i i m ∧ IntrinsicSum Q m m q ∧
      Within Q e o q n ∧ am_mul Q e o t x j ∧ am_mul Q e o j j u ∧
      IntrinsicSum Q u u N ∧ Within Q e o n N := by
  have grp := an_group w
  obtain ⟨p,two⟩ := grp.reversible.toProbeSum.total e e
  have hp := rc_succ (count_one w) two
  have np := ri_two_live w two
  have ne : ¬ SameRow Q p e := fun pe => am_one_live w
    (grp.cancel two (grp.reversible.toProbeSum.zero (ra_origin w) e).2 pe)
  have ha := count_mul w hs hs sq
  have hb := count_add w ha ha aa
  have nb := aq_live w ((ri_double w two).mpr aa) np (aq_live w sq ns ns)
  obtain ⟨_,x,r,q,v,N,_,hx,nx,xx,br,qn,pp,vq,nN⟩ :=
    bgr_scale w hp np ne hb nb hn bn
  obtain ⟨i,hi,sx⟩ := cd_mul w hs hx
  obtain ⟨m,_,ii⟩ := cd_mul w hi hi
  obtain ⟨j,hj,tx⟩ := cd_mul w (count_add w hs hs ss) hx
  obtain ⟨u,_,jj⟩ := cd_mul w hj hj
  have ar := aq_quad w sx sx sq xx ii
  have mm := ad_right w grp aa ar ar br
  have ij := (ri_double w two).mpr (ad_right w grp ss sx sx tx)
  have vm := aq_quad w ij ij pp ii jj
  exact ⟨x,i,m,q,j,u,N,hx,nx,sx,ii,mm,qn,tx,jj,ag_distrib w mm vm vm vq,nN⟩

#print axioms bhs_bracket
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
