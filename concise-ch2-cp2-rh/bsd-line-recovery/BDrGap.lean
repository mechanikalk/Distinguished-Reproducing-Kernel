import BDrSecants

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
variable {E₀ : X → Prop}

variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

theorem bdr_sign (w : rw_marked Q e o f M D P)
    (pt : BUPoint Q e o A B x y) (next : BUPoint Q e o A B x a) :
    SameRow Q y a ∨ IntrinsicSum Q y a o := by
  obtain ⟨_,_,_,_,_,_,_,⟨_,xx,xl⟩,Ax,ab,cB,yy,go'⟩ := pt
  obtain ⟨_,_,_,_,_,_,_,⟨_,uu,uj⟩,Au,kl,sB,vv,ho'⟩ := next
  have grp := an_group w
  have ak := am_congr w xl uj am_refl (am_congr w xx uu am_refl am_refl)
  have br := am_congr w Ax Au am_refl am_refl
  have cs := grp.single ((ag_rows w ak br am_refl).mp ab) kl
  have db := grp.single ((ag_rows w cs am_refl am_refl).mp cB) sB
  have gh := grp.cancel (an_swap w go') (an_swap w ho') db
  exact rr_square_split w (am_move w yy am_refl am_refl gh) vv

/-- Keep the squared difference, forgetting the slope and the signs. -/
theorem bdr_gap (w : rw_marked Q e o f M D P)
    (line : BULine Q e o A B x u z) (xu : IntrinsicSum Q x u s)
    (sz : IntrinsicSum Q s z a) (xg : IntrinsicSum Q x g u) (gg : am_mul Q e o g g h) :
    ∃ y v p r, BUPoint Q e o A B x y ∧ BUPoint Q e o A B u v ∧
      IntrinsicSum Q y p v ∧ am_mul Q e o p p r ∧ am_mul Q e o a h r := by
  obtain ⟨m,b,_,_,_,_,⟨y,i,pt,mx,ib⟩,⟨v,j,next,mu,jb⟩,_,xu',sz',mm⟩ := line
  have grp := an_group w
  have lx : BPLineAt Q e o o m b x y := ⟨x,i,(rc_add_zero w am_refl).mpr am_refl,mx,ib⟩
  have lu : BPLineAt Q e o o m b u v := ⟨u,j,(rc_add_zero w am_refl).mpr am_refl,mu,jb⟩
  obtain ⟨p,yp⟩ := grp.reversible.onto y v
  have mp := bp_line_gap w lx lu xg yp
  have sq := am_move w mm am_refl am_refl
    (grp.single ((ag_rows w (grp.single xu' xu) am_refl am_refl).mp sz') sz)
  obtain ⟨r,pp,_⟩ := am_total w (zr_axis w (zr_sub w next.2.1 pt.2.1 yp)) p
  exact ⟨y,v,p,r,pt,next,yp,pp,aq_quad w mp mp sq gg pp⟩

#print axioms bdr_sign
#print axioms bdr_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
