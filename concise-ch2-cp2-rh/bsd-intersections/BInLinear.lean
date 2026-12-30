import BInPass

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P G H : X → X → Prop}
variable {e o f a i p m x y z : X}

def BInLinear (Q : X → X → Prop) (e o a i x y z : X) : Prop :=
  ∃ b c, am_mul Q e o a x b ∧ am_mul Q e o i y c ∧ IntrinsicSum Q b c z

/-- Every proper divisor of a count missed by the prime is also missed.
    Thus the same linear relation holds through all three scans. -/
theorem bin_linear_pass (w : rw_marked Q e o f M D P)
    (src : BOData Q e o G) (aux : BOData Q e o H) (hp : CountPrime Q e o p)
    (ra : Aligned Q e a) (hi : rc_count Q e o i)
    (rel : ∀ m n x y z, rc_count Q e o m → ¬ CountDvd Q e o p m →
      am_mul Q e o p m n → G m x → H m y → G n z → BInLinear Q e o a i x y z)
    (hm : rc_count Q e o m) (pm : ¬ CountDvd Q e o p m)
    (left : BInPass Q e o G m x) (right : BInPass Q e o H m y)
    (line : BInPass Q e o (fun b v => ∃ t, am_mul Q e o p b t ∧ G t v) m z) :
    BInLinear Q e o a i x y z := by
  let L := fun b v => ∃ t, am_mul Q e o p b t ∧ G t v
  have col : BOData Q e o L := bb_pass_data w src hp.1 hp.2.1
  have plus := (an_group w).reversible.toProbeSum.total
  have ri := cd_axis w hi
  obtain ⟨d,hd,dm,scan⟩ := left
  have paired : ∃ r s, BOScan Q e o H m d r ∧ BOScan Q e o L m d s ∧
      BInLinear Q e o a i x r s := by
    refine scan (fun j u => ∃ r s, BOScan Q e o H m j r ∧ BOScan Q e o L m j s ∧
      BInLinear Q e o a i u r s) ?_ ?_
    · intro j u jo uo
      exact ⟨o,o,bo_start jo am_refl,bo_start jo am_refl,o,o,
        am_move w (am_zero_right w ra) am_refl (am_rev uo) am_refl,
        am_zero_right w ri,(rc_add_zero w am_refl).mpr am_refl⟩
    rintro j b u v hj ⟨r,s,prev,old,h,k,au,ir,hk⟩ jb (⟨hit,l,bl,ul⟩|⟨miss,uv⟩)
    · have hb := rc_succ hj jb
      have nb := roc_live w hj jb
      obtain ⟨q,bq⟩ := aux.1 b hb nb
      obtain ⟨w',t,pb,tw⟩ := col.1 b hb nb
      obtain ⟨c,f',al,iq,cf⟩ := rel b t l q w' hb (fun bad => pm (cd_trans w bad hit)) pb bl bq tw
      obtain ⟨R,rq⟩ := plus r q
      obtain ⟨S,sw⟩ := plus s w'
      obtain ⟨U,av,_⟩ := am_total w ra v
      obtain ⟨V,iR,_⟩ := am_total w ri R
      exact ⟨R,S,bo_next hj prev jb (.inl ⟨hit,q,bq,rq⟩),
        bo_next hj old jb (.inl ⟨hit,w',⟨t,pb,tw⟩,sw⟩),
        U,V,av,iR,bp_grid w hk cf sw (ag_distrib w ul au al av) (ag_distrib w rq ir iq iR)⟩
    exact ⟨r,s,bo_next hj prev jb (.inr ⟨miss,am_refl⟩),
      bo_next hj old jb (.inr ⟨miss,am_refl⟩),h,k,am_move w au am_refl uv am_refl,ir,hk⟩
  obtain ⟨r,s,prev,old,h,k,ax,ir,hk⟩ := paired
  have nm : ¬ SameRow Q m o := fun mo => pm (cd_zero w hp.1 mo)
  have ry := (bin_data w aux).2.2 m m r y hm nm am_refl ⟨d,hd,dm,prev⟩ right
  have sz := (bin_data w col).2.2 m m s z hm nm am_refl ⟨d,hd,dm,old⟩ line
  exact ⟨h,k,ax,am_move w ir am_refl ry am_refl,(ag_rows w am_refl am_refl sz).mp hk⟩

#print axioms BInLinear
#print axioms bin_linear_pass
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
