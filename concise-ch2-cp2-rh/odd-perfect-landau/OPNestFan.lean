import OPNestPrep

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

/-- One short block has H distinct large marks. For each selected
    mark, H distinct marks across the scan carry its cofactor. -/
theorem op_nest_fan {F H J : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (six : am_mul Q e o t d s) (eighteen : am_mul Q e o s t u)
    (eight : am_mul Q e o l d i) (scale : am_mul Q e o i u j)
    (double : am_mul Q e o j d J) (jm : am_mul Q e o J H m)
    (hg : rc_count Q e o g) (ng : ¬ SameRow Q g o) (dg : am_mul Q e o d g F)
    (hH : rc_count Q e o H) (nH : ¬ SameRow Q H o) :
    ∃ r z, am_mul Q e o F m r ∧
      rc_count Q e o z ∧ (¬ SameRow Q z o) ∧
    ∀ L h k u v, rc_count Q e o L → Within Q e o z L → am_mul Q e o H L h →
      am_mul Q e o J h k → am_mul Q e o F k u → am_mul Q e o r u v →
    ∃ a S P', OPResidueBand Q e o L a ∧ OPRowProduct Q e o S H P' ∧
      ∀ p, S p → OPManyBlock Q e o F k v m p a ∧
        ∃ q R y, OPResidueBand Q e o L q ∧ OPNestHit Q e o F k v p q ∧
          OPRowProduct Q e o R H y ∧ ∀ p', R p' → OPNestHit Q e o F k v p' q := by
  obtain ⟨r,z,fr,hz,nz,supply⟩ :=
    op_nest_supply w two three four six eighteen eight scale double jm hg ng dg hH nH
  refine ⟨r,z,fr,hz,nz,?_⟩
  intro L h k u v hL low HL jh fk ru
  obtain ⟨D',h',W,hD,nD,dbl,pow,choose⟩ := supply L h k u v hL low HL jh fk ru
  refine op_crowd_fan (T := OPManyBlock Q e o F k v m) (A := OPNestHit Q e o F k v)
    w hH hL (count_mul w hH hL HL) hD nD HL dbl pow ?_ ?_ ?_
  · rintro p a a' ⟨hp,vp,y,z,i,hy,yz,ma,band,hit⟩ eq
    exact ⟨hp,vp,y,z,i,hy,yz,am_move w ma am_refl eq am_refl,band,hit⟩
  · rintro p q q' ⟨hp,vp,a,x,b,n,band,fa,xx,be,pq⟩ eq
    exact ⟨hp,vp,a,x,b,n,band,fa,xx,be,am_move w pq am_refl eq am_refl⟩
  intro E hE nE ew
  obtain ⟨p,q,a,hit,block,hp,pd,bq,ba,miss⟩ := choose E hE nE ew
  exact ⟨p,a,q,block,hit,hp,pd,ba,bq,miss⟩

#print axioms op_nest_fan
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
