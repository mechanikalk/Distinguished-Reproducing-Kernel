import BEColumnStep

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f A B h g a b c d i j k l m n p q r s t u v x y z N Z : X}

/-- Advance twice from the coefficient at b. Multiplication of the
    continuant identity by the common cofactor gives the three readings
    at b, pb and p²b. -/
theorem be_column_pair (w : rw_marked Q e o f M D P)
    (law : BULaw Q e o (BULocal Q e o A B h)) (hp : CountPrime Q e o p)
    (keep : ¬ CountDvd Q e o p h) (fp : BUCoeff Q e o A B h p a)
    (hb : rc_count Q e o b) (pb : am_mul Q e o p b m) (pm : am_mul Q e o p m n)
    (fz : BUCoeff Q e o A B h b z) (fy : BUCoeff Q e o A B h m y)
    (fx : BUCoeff Q e o A B h n x) :
    ∃ l r, am_mul Q e o p z l ∧ am_mul Q e o a y r ∧ IntrinsicSum Q x l r := by
  obtain ⟨N,Z,k,d,c,u,i,v,read,NZ,pow,walk,hc,pc,dc,prev,uv⟩ :=
    be_column_start w law hp keep hb fz
  obtain ⟨_,_,_,_,scan,ce⟩ := id read
  have hZ := whole_neg w (.inl (rc_succ (count_read_counts w scan).2.1 ce)) NZ
  obtain ⟨_,_,U,_,next,run,one,mid,Uv⟩ :=
    be_column_next w law hp keep read NZ hZ pow walk hc pc dc prev pb fy
  obtain ⟨_,_,_,_,_,_,two,_,Vv⟩ :=
    be_column_next w law hp keep read NZ hZ next run hc pc mid prev pm fx
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have rp := cd_axis w hp.1
  obtain ⟨s,pZ⟩ := plus p Z
  obtain ⟨t,se⟩ := plus s e
  obtain ⟨X',Y,step⟩ := norm_step_total w (am_star_axis w (whole_real w hZ)) rp e e
  have first : BQRepeat Q e o p Z e X' Y := fun _ start add =>
    add o e e e X' Y (start o am_refl) (grp.reversible.toProbeSum.zero (ra_origin w) e).1 step
  have rX := am_star_axis w (whole_real w (bu_signed w hp.1 hZ first).1)
  have Xa := bu_unique w law (bu_at w hp (.inr ⟨keep,N,Z,Y,read,NZ,first⟩) rX) fp
  have ta := am_trans (am_rev (continuant_first w step pZ se)) Xa
  have sa := (ag_rows w am_refl am_refl ta).mp se
  have ra := am_along rX Xa
  obtain ⟨l,pz,_⟩ := am_total w rp z
  obtain ⟨r,ay,_⟩ := am_total w ra y
  obtain ⟨_,pu,_⟩ := am_total w rp u
  obtain ⟨_,aU,_⟩ := am_total w ra U
  have add := continuant w pZ sa one two pu aU
  exact ⟨l,r,pz,ay,bx_scale w uv Uv Vv pu aU add pz ay⟩

/-- If the second spacing misses, the new prime is itself the whole
    block. Otherwise use the two steps on the same column. -/
theorem be_column_multiple (w : rw_marked Q e o f M D P)
    (law : BULaw Q e o (BULocal Q e o A B h)) (hp : CountPrime Q e o p)
    (keep : ¬ CountDvd Q e o p h) (fp : BUCoeff Q e o A B h p a)
    (hm : rc_count Q e o m) (pm : am_mul Q e o p m n)
    (fx : BUCoeff Q e o A B h n x) (fy : BUCoeff Q e o A B h m y)
    (stride : BKStride Q e o (BUCoeff Q e o A B h) p m z) :
    ∃ l r, am_mul Q e o p z l ∧ am_mul Q e o a y r ∧ IntrinsicSum Q x l r := by
  rcases stride with ⟨b,hb,pb,fz⟩|⟨miss,zo⟩
  · exact be_column_pair w law hp keep fp hb pb pm fz fy fx
  have entry := law p e hp (count_one w)
  obtain ⟨u,loc⟩ := entry.1
  have ru := am_star_axis w (whole_real w (entry.2.1 u loc))
  have ua := bu_unique w law (bu_at w hp loc ru) fp
  obtain ⟨s,uy,_⟩ := am_total w ru y
  have rp := cd_axis w hp.1
  have step : BUCoeff Q e o A B h n s :=
    bu_push ⟨hp,am_one_live w,rpow_one w rp,hm,miss,pm⟩ loc fy uy
  exact ⟨o,x,am_move w (am_zero_right w rp) am_refl (am_rev zo) am_refl,
    am_move w uy ua am_refl (bu_unique w law step fx),
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) x).2⟩

#print axioms be_column_pair
#print axioms be_column_multiple
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
