import OPChorusFan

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

/-- Subdivide each long block into T shorter blocks. The number of
    admissible cofactors stays fixed. A short block therefore keeps H
    marks whose individual cofactors each occur HT times in the scan. -/
theorem op_chorus_block {F H J T G I : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (six : am_mul Q e o t d s) (eighteen : am_mul Q e o s t u)
    (eight : am_mul Q e o l d i) (scale : am_mul Q e o i u j)
    (double : am_mul Q e o j d J) (jm : am_mul Q e o J H m)
    (hg : rc_count Q e o g) (ng : ¬ SameRow Q g o) (dg : am_mul Q e o d g F)
    (hH : rc_count Q e o H) (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (ht : rc_count Q e o T) (tg : am_mul Q e o H T G) (nG : ¬ SameRow Q G o)
    (mi : am_mul Q e o m T I) :
    ∃ r z, am_mul Q e o F I r ∧
      rc_count Q e o z ∧ (¬ SameRow Q z o) ∧
    ∀ B L h k u v, rc_count Q e o B → Within Q e o z B →
      am_mul Q e o T B L → am_mul Q e o G B h →
      am_mul Q e o J h k → am_mul Q e o F k u → am_mul Q e o r u v →
    ∃ a S P', OPResidueBand Q e o L a ∧ OPRowProduct Q e o S H P' ∧
      ∀ p, S p → OPManyBlock Q e o F k v m p a ∧
        ∃ q R y, OPResidueBand Q e o B q ∧ OPNestHit Q e o F k v p q ∧
          OPRowProduct Q e o R G y ∧ ∀ p', R p' → OPNestHit Q e o F k v p' q := by
  have jg := op_reassociate w jm tg mi
  have hG := count_mul w hH ht tg
  obtain ⟨r,z,fr,hz,nz,supply⟩ :=
    op_nest_supply w two three four six eighteen eight scale double jg hg ng dg hG nG
  refine ⟨r,z,fr,hz,nz,?_⟩
  intro B L h k u v hB low tb gb jh fk ru
  have hL := count_mul w ht hB tb
  have HL := op_reassociate w tg tb gb
  have ml := am_compose w jm HL jh
  obtain ⟨D',h',W,hD,nD,dbl,pow,choose⟩ := supply B h k u v hB low gb jh fk ru
  refine op_chorus_fan (T := OPManyBlock Q e o F k v m) (A := OPNestHit Q e o F k v)
    w hH hL hG hB (count_mul w hH hL HL) hD nD HL gb dbl pow ?_ ?_ ?_
  · rintro p a a' ⟨hp,vp,y,z,i,hy,yz,ma,band,hit⟩ eq
    exact ⟨hp,vp,y,z,i,hy,yz,am_move w ma am_refl eq am_refl,band,hit⟩
  · rintro p q q' ⟨hp,vp,a,x,b,n,band,fa,xx,be,pq⟩ eq
    exact ⟨hp,vp,a,x,b,n,band,fa,xx,be,am_move w pq am_refl eq am_refl⟩
  intro E hE nE ew
  obtain ⟨p,q,_,hit,_,hp,pd,bq,_,miss⟩ := choose E hE nE ew
  obtain ⟨_,vp,i,x,c,N,band,fi,xx,ce,pq⟩ := hit
  obtain ⟨a,y,z,ba,hy,yz,ma,yi,iz⟩ := op_many_label w hm nm hL ml band
  exact ⟨p,a,q,⟨hp,vp,y,z,i,hy,yz,ma,band,band.1,yi,iz,x,c,N,fi,xx,ce,⟨q,bq.1,pq⟩⟩,
    ⟨hp,vp,i,x,c,N,band,fi,xx,ce,pq⟩,hp,pd,ba,bq,miss⟩

#print axioms op_chorus_block
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
