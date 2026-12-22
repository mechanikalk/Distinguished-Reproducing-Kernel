import OPInsideRemainder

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

variable {G : X → X → Prop} {L W : X}

/-- A single comparison of two positive readings decides existence
    and supplies the input row constructively. -/
theorem op_inside_batch (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e h)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) (mm : am_mul Q e o m m L)
    (run : OPGridRun Q e o (OPGridDist Q e o m) L G W)
    (hW : rc_count Q e o W) (nW : ¬ SameRow Q W o)
    (prod : OPBatch Q e o d o k u) (km : Within Q e o k m) (dk : am_mul Q e o d k x)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e n)
    (tn : am_mul Q e o t n s) (gl : am_mul Q e o h L g) (sg : Within Q e o s g) :
    (¬ CountDvd Q e o u W) ↔ ∃ j b c v, OPResidueBand Q e o k j ∧ am_mul Q e o d j b ∧
      Within Q e o m b ∧ am_mul Q e o b b c ∧ IntrinsicSum Q c e v ∧ CountPrime Q e o v := by
  have hd := rc_succ (count_one w) two
  obtain ⟨_,hu,nu⟩ := op_batch_live w hd (rc_null am_refl) prod
  constructor
  · intro diff
    obtain ⟨r,hr,_,part⟩ := op_part_miss w hu nu hW diff
    obtain ⟨j,b,c,v,band,dj,mb,bb,ce,hv,_⟩ := op_inside_part w two three four five hm nm mm run hW nW prod km dk xx ae tn gl sg hr part
    exact ⟨j,b,c,v,band,dj,mb,bb,ce,hv⟩
  rintro ⟨j,b,c,v,band,dj,mb,bb,ce,hv⟩ uw
  have vu := op_batch_include w hd (rc_null am_refl) prod band dj
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) b).1 bb ce
  exact op_inside_miss w hm mm (count_mul w hd band.1 dj) mb bb ce hv run (cd_trans w vu uw)

#print axioms op_inside_batch
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
