import OPIsolateClose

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


/-- Choose the precision solely from the coefficient bound and
    prime count. For the next level use T=B(k+1), H from BT,
    then S=2H(B+1) and Y from BS. Both precede the input. -/
theorem op_isolate_step {B : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hk : rc_count Q e o k) (hB : rc_count Q e o B) :
    ∃ L, OPIsolate Q e o d l k B L := by
  refine rc_induct hk (fun i => ∀ B, rc_count Q e o B →
    ∃ L, OPIsolate Q e o d l i B L) ?_ ?_ B hB
  · exact fun _ ko _ _ => ⟨e,op_isolate_start w ko⟩
  intro i j hi ih ij B hB
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨C,be⟩ := plus B e
  obtain ⟨T,hT,bt⟩ := cd_mul w hB (rc_succ hi ij)
  obtain ⟨F,hF,bf⟩ := cd_mul w hB hT
  obtain ⟨H,first⟩ := ih F hF
  obtain ⟨I,hh⟩ := plus H H
  have hI := count_add w first.1 first.1 hh
  obtain ⟨E,hE,it⟩ := cd_mul w hI hT
  obtain ⟨S,hS,ic⟩ := cd_mul w hI (rc_succ hB be)
  obtain ⟨R,hR,bs⟩ := cd_mul w hB hS
  obtain ⟨Y,second⟩ := ih R hR
  obtain ⟨Z,hZ,sy⟩ := cd_mul w hS second.1
  obtain ⟨z,ez⟩ := plus E Z
  obtain ⟨L,ze⟩ := plus z e
  have hz := count_add w hE hZ ez
  have last : Within Q e o z L := ⟨e,count_one w,ze⟩
  exact ⟨L,op_isolate_close w two three four ij hB be bt bf first hh it
    (within_trans w ⟨Z,hZ,ez⟩ last) ic bs second sy (within_trans w ⟨E,hE,an_swap w ez⟩ last)
    (rc_succ hz ze) (roc_live w hz ze)⟩

/-- In particular no positive excess is possible in the narrow
    range with four dividing the input coefficient only. -/
theorem op_isolate_once {B : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hk : rc_count Q e o k) (hB : rc_count Q e o B) :
    ∃ L, OPIsolate Q e o d l k B L ∧
      ∀ n c s u v r z g y, DivisorRead Q e o n c s → (¬ CountDvd Q e o d n) → OPFew Q e o n k →
        rc_count Q e o u → Within Q e o u B → CountDvd Q e o l u →
        rc_count Q e o v → (¬ SameRow Q v o) → am_mul Q e o u n r → am_mul Q e o v s z →
        (¬ CountDvd Q e o l z) → rc_count Q e o g → IntrinsicSum Q r g z →
        am_mul Q e o L g y → Within Q e o n y := by
  obtain ⟨L,cut⟩ := op_isolate_step w two three four hk hB
  refine ⟨L,cut,?_⟩
  intro n c s u v r z g y read odd few hu ub lu hv nv un vs miss hg rg lg
  have du := cd_trans w (show CountDvd Q e o d l from
    ⟨d,rc_succ (count_one w) two,op_four w two three four⟩) lu
  have hn := (count_read_counts w read.2).1
  refine (op_bound w hn (count_mul w cut.1 hg lg)).resolve_right fun yn => ?_
  exact op_isolate_high w cut.1 hn lu un miss hg rg lg yn (cut.2.2 n c s read odd few
    ⟨u,v,r,z,g,y,hu,ub,du,hv,nv,un,vs,miss,hg,rg,lg,yn,.inr lu⟩)

#print axioms op_isolate_step
#print axioms op_isolate_once
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
