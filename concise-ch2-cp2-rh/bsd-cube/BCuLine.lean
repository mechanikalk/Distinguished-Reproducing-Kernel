import BCuLoss
import BCuSecant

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ u₁ v₁ t₁ p₁ q₁ s₁ : X}

theorem bcu_reverse (w : rw_marked Q e o f M D P)
    (pt : BUPoint Q e o A B x y) (yb : IntrinsicSum Q y b o) :
    BUPoint Q e o A B x b := by
  obtain ⟨rx,ry,r,s,t,u,v,cube,Ax,rs,tB,yy,vo⟩ := pt
  exact ⟨rx,zr_sub w (zr_whole w (.inl (rc_null am_refl))) ry yb,
    r,s,t,u,v,cube,Ax,rs,tB,bs_neg_sq w yy yb,vo⟩

theorem bcu_at_move (w : rw_marked Q e o f M D P)
    (hit : BPLineAt Q e o o m d x y)
    (mm : SameRow Q m m₁) (dd : SameRow Q d d₁)
    (xx : SameRow Q x x₁) (yy : SameRow Q y y₁) : BPLineAt Q e o o m₁ d₁ x₁ y₁ := by
  obtain ⟨l,z,xo,ml,zd⟩ := hit
  exact ⟨l,z,(ag_rows w xx am_refl am_refl).mp xo,
    am_move w ml mm am_refl am_refl,(ag_rows w am_refl dd yy).mp zd⟩

theorem bcu_intercept (w : rw_marked Q e o f M D P)
    (left : BPLineAt Q e o o m d x y) (right : BPLineAt Q e o o m₁ d₁ x y)
    (eq : SameRow Q m m₁) : SameRow Q d d₁ := by
  obtain ⟨a,b,xo,ma,bd⟩ := left
  obtain ⟨c,r,xc,mc,rd⟩ := right
  have br := am_congr w ma mc eq ((an_group w).single xo xc)
  exact (an_group w).cancel ((ag_rows w br am_refl am_refl).mp bd) rd am_refl

theorem bcu_slope (w : rw_marked Q e o f M D P)
    (pt : BUPoint Q e o A B x y) (next : BUPoint Q e o A B u v)
    (ne : ¬ SameRow Q x u)
    (first : BPLineAt Q e o o m d x y) (second : BPLineAt Q e o o m d u v)
    (left : BPLineAt Q e o o m₁ d₁ x y) (right : BPLineAt Q e o o m₁ d₁ u v) :
    SameRow Q m m₁ := by
  obtain ⟨_,_,_,_,_,_,single⟩ := bp_slope w (zr_whole w (.inl (rc_null am_refl)))
    pt.1 pt.2.1 next.1 next.2.1 ne
  exact am_trans (am_rev (single m d first second).1) (single m₁ d₁ left right).1

theorem bcu_third (w : rw_marked Q e o f M D P)
    (first : BCuChord Q e o A B x y u v z t m d)
    (second : BCuChord Q e o A B x y u₁ v₁ z₁ t₁ m₁ d₁)
    (ne : ¬ SameRow Q x u) (uu : SameRow Q u u₁) (vv : SameRow Q v v₁) :
    SameRow Q z z₁ ∧ SameRow Q t t₁ := by
  obtain ⟨pt,other,_,_,_,xy,uv,zt,l,r,xu,lz,mm⟩ := first
  obtain ⟨_,_,_,_,_,xy',uv',zt',a,b,xu',az,mm'⟩ := second
  have eq := bcu_slope w pt other ne xy uv xy'
    (bcu_at_move w uv' am_refl am_refl (am_rev uu) (am_rev vv))
  have la := (an_group w).single ((ag_rows w am_refl uu am_refl).mp xu) xu'
  have zz := (an_group w).cancel ((ag_rows w la am_refl am_refl).mp lz) az
    (am_congr w mm mm' eq eq)
  exact ⟨zz,bp_ordinate w (bcu_at_move w zt eq (bcu_intercept w xy xy' eq) zz am_refl) zt'⟩

theorem bcu_on (w : rw_marked Q e o f M D P)
    (pt : BUPoint Q e o A B x y) (hit : BPLineAt Q e o o m d x y) : BUOn Q e o A B m d x := by
  obtain ⟨r,a,xo,mr,ad⟩ := hit
  exact ⟨y,a,pt,am_move w mr am_refl (am_rev ((rc_add_zero w am_refl).mp xo)) am_refl,ad⟩

/-- The same chord can be used in either direction. -/
theorem bcu_lines (w : rw_marked Q e o f M D P)
    (chord : BCuChord Q e o A B x y u v z t m d) :
    BULine Q e o A B x u z ∧ BULine Q e o A B z u x := by
  obtain ⟨pt,other,last,rm,rd,xy,uv,zt,l,r,xu,lz,mm⟩ := chord
  obtain ⟨k,zu⟩ := (an_group w).reversible.toProbeSum.total z u
  have kx := an_swap w (az_rotate w xu (an_swap w zu) lz)
  exact ⟨⟨m,d,l,r,rm,rd,bcu_on w pt xy,bcu_on w other uv,bcu_on w last zt,xu,lz,mm⟩,
    ⟨m,d,k,r,rm,rd,bcu_on w last zt,bcu_on w other uv,bcu_on w pt xy,zu,kx,mm⟩⟩

#print axioms bcu_reverse
#print axioms bcu_at_move
#print axioms bcu_intercept
#print axioms bcu_slope
#print axioms bcu_third
#print axioms bcu_on
#print axioms bcu_lines
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
