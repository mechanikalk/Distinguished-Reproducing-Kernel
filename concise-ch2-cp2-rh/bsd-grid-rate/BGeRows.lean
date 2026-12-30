import BGeBase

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

theorem bge_mul (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (ha : Whole Q e o a) :
    ∃ H, BOData Q e o H ∧ BGeMul Q e o a F H := by
  have ra := am_star_axis w (whole_real w ha)
  refine ⟨fun n y => ∃ x, F n x ∧ am_mul Q e o a x y,⟨?_,?_,?_⟩,?_⟩
  · intro n hn nn
    obtain ⟨x,nx⟩ := data.1 n hn nn
    obtain ⟨y,ax,_⟩ := am_total w ra x
    exact ⟨y,x,nx,ax⟩
  · rintro n y hn nn ⟨x,nx,ax⟩
    exact whole_mul w ha (data.2.1 n x hn nn nx) ax
  · rintro n m u v hn nn nm ⟨p,np,ap⟩ ⟨q,mq,aq⟩
    exact am_congr w ap aq am_refl (data.2.2 n m p q hn nn nm np mq)
  rintro n x y hn nn nx ⟨p,np,ap⟩
  exact am_move w ap am_refl (data.2.2 n n p x hn nn am_refl np nx) am_refl

theorem bge_sub (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (out : BOData Q e o G) :
    ∃ H, BOData Q e o H ∧ BGeAdd Q e o H G F := by
  have grp := an_group w
  refine ⟨fun n z => ∃ x y, F n x ∧ G n y ∧ IntrinsicSum Q z y x,⟨?_,?_,?_⟩,?_⟩
  · intro n hn nn
    obtain ⟨x,nx⟩ := data.1 n hn nn
    obtain ⟨y,ny⟩ := out.1 n hn nn
    obtain ⟨z,yz⟩ := grp.reversible.onto y x
    exact ⟨z,x,y,nx,ny,an_swap w yz⟩
  · rintro n z hn nn ⟨x,y,nx,ny,zy⟩
    obtain ⟨a,ya,_⟩ := grp.inverse y
    exact whole_add w (data.2.1 n x hn nn nx) (whole_neg w (out.2.1 n y hn nn ny) ya)
      (ro_back w zy ya)
  · rintro n m z t hn nn nm ⟨x,y,nx,ny,zy⟩ ⟨u,v,mu,mv,tv⟩
    have yv := out.2.2 n m y v hn nn nm ny mv
    exact grp.cancel (an_swap w ((ag_rows w am_refl yv am_refl).mp zy)) (an_swap w tv)
      (data.2.2 n m x u hn nn nm nx mu)
  rintro n z y x hn nn ⟨u,v,nu,nv,zv⟩ ny nx
  exact (ag_rows w am_refl (out.2.2 n n v y hn nn am_refl nv ny)
    (data.2.2 n n u x hn nn am_refl nu nx)).mp zv

theorem bge_residual (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (ha : Whole Q e o a) (hb : Whole Q e o b) :
    ∃ R, BOData Q e o R ∧ BGeResidual Q e o a b F R := by
  obtain ⟨T,out,mul⟩ := bge_mul w data hb
  have con : BOData Q e o (BAOnes Q a) := by
    refine ⟨fun _ _ _ => ⟨a,am_refl⟩,?_,?_⟩
    · exact fun _ _ _ _ hit => bo_whole w ha (am_rev hit)
    exact fun _ _ _ _ _ _ _ l r => am_trans l (am_rev r)
  obtain ⟨R,src,add⟩ := bge_sub w out con
  refine ⟨R,src,?_⟩
  intro n x y z hn nn nx ny bx
  obtain ⟨v,nv⟩ := out.1 n hn nn
  exact (ag_rows w am_refl am_refl (am_congr w (mul n x v hn nn nx nv)
    bx am_refl am_refl)).mp (add n y a v hn nn ny am_refl nv)

#print axioms bge_mul
#print axioms bge_sub
#print axioms bge_residual
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
