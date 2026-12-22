import OPCloseNext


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


/-- With four short steps, either the gaps or the marks
    traverse all five residues. Both alternatives force a
    mark divisible by five. -/
theorem op_close_block {F y0 y1 y2 y3 y4 p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 : X}
    (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (m0 : OPCloseAt Q e o F y0 p0 r0 k)
    (m1 : OPCloseAt Q e o F y1 p1 r1 k)
    (m2 : OPCloseAt Q e o F y2 p2 r2 k)
    (m3 : OPCloseAt Q e o F y3 p3 r3 k)
    (m4 : OPCloseAt Q e o F y4 p4 r4 k)
    (a1 : IntrinsicSum Q p0 r0 y1) (b1 : IntrinsicSum Q r0 k r1)
    (a2 : IntrinsicSum Q p1 r1 y2) (b2 : IntrinsicSum Q r1 k r2)
    (a3 : IntrinsicSum Q p2 r2 y3) (b3 : IntrinsicSum Q r2 k r3)
    (a4 : IntrinsicSum Q p3 r3 y4) (b4 : IntrinsicSum Q r3 k r4) : False := by
  have hF := op_five_prime w two three four five
  have hk := m0.2.2.2.2.2.1
  obtain ⟨hp0,fp0,hr0,_,s0,_,_,_,_,rr0,ce0,pk0⟩ := m0
  have miss0 := op_close_unit w two three four five hp0 fp0 hr0 hk rr0 ce0 pk0
  obtain ⟨hp1,fp1,hr1,_,s1,_,_,_,_,rr1,ce1,pk1⟩ := m1
  have miss1 := op_close_unit w two three four five hp1 fp1 hr1 hk rr1 ce1 pk1
  obtain ⟨hp2,fp2,hr2,_,s2,_,_,_,_,rr2,ce2,pk2⟩ := m2
  have miss2 := op_close_unit w two three four five hp2 fp2 hr2 hk rr2 ce2 pk2
  obtain ⟨hp3,fp3,hr3,_,s3,_,_,_,_,rr3,ce3,pk3⟩ := m3
  have miss3 := op_close_unit w two three four five hp3 fp3 hr3 hk rr3 ce3 pk3
  obtain ⟨hp4,fp4,hr4,_,s4,_,_,_,_,rr4,ce4,pk4⟩ := m4
  have miss4 := op_close_unit w two three four five hp4 fp4 hr4 hk rr4 ce4 pk4
  have hd := rc_succ (count_one w) two
  rcases cd_decide w hF.1 hk with fk|free
  · obtain ⟨V,uu⟩ := (an_group w).reversible.toProbeSum.total r0 r0
    have hv := count_add w hr0 hr0 uu
    have fd : ¬ CountDvd Q e o F d := fun hit => read_no_back w
      ⟨t,rc_succ hd three,roc_live w hd three,az_rotate w (az_rotate w three two four) three five⟩
      (divisor_within w hF.1 (roc_live w (count_one w) two) hit)
    have fv : ¬ CountDvd Q e o F V := fun hit => miss0.1 fk
      ((count_euclid w hF hd hr0 ((ri_double w two).mpr uu) hit).resolve_left fd)
    have u0 := residue_refl w hr0 hF.1 hF.2.1
    obtain ⟨u1,g1⟩ := op_close_stride w hF hp0.1 hr0 fk u0 uu b1 a1 s1
    obtain ⟨u2,g2⟩ := op_close_stride w hF hp1.1 hr1 fk u1 uu b2 a2 s2
    obtain ⟨u3,g3⟩ := op_close_stride w hF hp2.1 hr2 fk u2 uu b3 a3 s3
    obtain ⟨_,g4⟩ := op_close_stride w hF hp3.1 hr3 fk u3 uu b4 a4 s4
    rcases op_close_cover w two three four five hv fv hF.1 hp0.1 hp1.1 hp2.1 hp3.1 hp4.1
      g1 g2 g3 g4 with hit|hit|hit|hit|hit
    · exact fp0 (residue_dvd_transport w hF.1 (residue_symm hit) (cd_self w hF.1))
    · exact fp1 (residue_dvd_transport w hF.1 (residue_symm hit) (cd_self w hF.1))
    · exact fp2 (residue_dvd_transport w hF.1 (residue_symm hit) (cd_self w hF.1))
    · exact fp3 (residue_dvd_transport w hF.1 (residue_symm hit) (cd_self w hF.1))
    · exact fp4 (residue_dvd_transport w hF.1 (residue_symm hit) (cd_self w hF.1))
  rcases op_close_cover w two three four five hk free hd hr0 hr1 hr2 hr3 hr4
    ⟨r1,b1,residue_refl w hr1 hF.1 hF.2.1⟩
    ⟨r2,b2,residue_refl w hr2 hF.1 hF.2.1⟩
    ⟨r3,b3,residue_refl w hr3 hF.1 hF.2.1⟩
    ⟨r4,b4,residue_refl w hr4 hF.1 hF.2.1⟩ with hit|hit|hit|hit|hit
  · exact miss0.2 free hit
  · exact miss1.2 free hit
  · exact miss2.2 free hit
  · exact miss3.2 free hit
  · exact miss4.2 free hit

#print axioms op_close_block
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
