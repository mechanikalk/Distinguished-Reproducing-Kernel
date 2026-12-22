import ParticleBasis
import ParticleContraction
import ParticleIndependent

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- Convert the two coefficient systems on actual points of the
    recovered chart. No change of input or normalization is needed. -/
theorem particle_basis_at (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (third : am_mul Q e o t h e) (twice : IntrinsicSum Q h h p)
    (ra : Aligned Q e a) (rb : Aligned Q e b) (rc : Aligned Q e c) (rd : Aligned Q e d)
    (coords : DegreeCoordinates Q e o h p a b c d I J N W) :
    ∀ x u q s m B C D z, DegreeRow Q e o K x u q s m B C D →
      (Blend Q e o m B C D I J N W z ↔ RayValue Q e o q a b c d z) := by
  intro x u q s m B C D z row
  obtain ⟨_,qq,qd,one,lin,quad,cub⟩ := particle_row_moments w kc lp two three third twice row
  exact particle_basis w ra rb rc rd coords qq qd one lin quad cub

/-- Invert the triangular coordinate identities by row cancellation. -/
theorem particle_triangular (w : rw_marked Q e o f M D₀ P) (nh : ¬ SameRow Q h o)
    (left : DegreeCoordinates Q e o h p a b c d I J N W)
    (right : DegreeCoordinates Q e o h p i j n l A E F G)
    (agree : SameRow Q I A ∧ SameRow Q J E ∧ SameRow Q N F ∧ SameRow Q W G) : SameRow Q a i ∧ SameRow Q b j ∧ SameRow Q c n ∧ SameRow Q d l := by
  obtain ⟨ai,_,_,_,_,_,hb,pb,hc,au,av,gw,ab,_,xc,yd⟩ := left
  obtain ⟨ia,_,_,_,_,_,hj,pj,hn,iu,iv,fw,ij,_,xn,yl⟩ := right
  obtain ⟨ia',je,nf,wg⟩ := agree
  have same := am_trans (am_trans ai ia') (am_rev ia)
  have g := an_group w
  have bj := (am_cancel w nh hb hj).mpr (g.cancel ((ag_rows w same am_refl am_refl).mp au) iu je)
  have gg := g.single ((ag_rows w same (am_congr w pb pj am_refl bj) am_refl).mp av) iv
  have cn := (am_cancel w nh hc hn).mpr (g.cancel ((ag_rows w gg am_refl am_refl).mp gw) fw nf)
  have xx := g.single ((ag_rows w same bj am_refl).mp ab) ij
  have yy := g.single ((ag_rows w xx cn am_refl).mp xc) xn
  exact ⟨same,bj,cn,g.cancel ((ag_rows w yy am_refl am_refl).mp yd) yl wg⟩

/-- Four attained order shells distinguish cubics of the measured
    quadrance. Only one common observation per shell is used. -/
theorem particle_identify (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (third : am_mul Q e o t h e) (twice : IntrinsicSum Q h h p)
    (ra : Aligned Q e a) (rb : Aligned Q e b) (rc : Aligned Q e c) (rd : Aligned Q e d)
    (ri : Aligned Q e i) (rj : Aligned Q e j) (rn : Aligned Q e n) (rl : Aligned Q e l)
    (agree : (∀ u, SectionOrder Q e o K u → ∃ x q s m B C D z,
      DegreeRow Q e o K x u q s m B C D ∧
      RayValue Q e o q a b c d z ∧ RayValue Q e o q i j n l z)) :
    SameRow Q a i ∧ SameRow Q b j ∧ SameRow Q c n ∧ SameRow Q d l := by
  have rh := ad_axis w (am_reverse w third)
  have rp := an_sum_axis w rh rh twice
  have nh := fun ho => am_one_live w ((am_zero w third).mpr (.inr ho))
  obtain ⟨I,J,N,W,_,_,_,_,left⟩ := particle_coordinates w rh rp ra rb rc rd
  obtain ⟨A,E,F,G,_,_,_,_,right⟩ := particle_coordinates w rh rp ri rj rn rl
  apply particle_triangular w nh left right
  apply particle_distinguish w kc lp two three
  intro u order
  obtain ⟨x,q,s,m,B,C,D,z,row,read,test⟩ := agree u order
  exact ⟨x,q,s,m,B,C,D,z,row,
    (particle_basis_at w kc lp two three third twice ra rb rc rd left x u q s m B C D z row).mpr read,
    (particle_basis_at w kc lp two three third twice ri rj rn rl right x u q s m B C D z row).mpr test⟩

#print axioms particle_basis_at
#print axioms particle_triangular
#print axioms particle_identify
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
