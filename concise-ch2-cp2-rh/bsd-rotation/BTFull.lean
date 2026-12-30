import BTLabelGrid
import BTLabelPair
import BTLabelOut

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
variable {g h A B E F G H J N R S T U V W Y Z : X}

/-- With x nonsquare the two successive readings fill every
    available position. Missing y would leave room in a full scan. -/
theorem bt_full (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (hp : CountPrime Q e o p)
    (hx : rc_count Q e o x) (px : ¬ CountDvd Q e o p x)
    (hy : rc_count Q e o y) (xy : am_mul Q e o x y z)
    (nx : ¬ BTRoot Q e o p x) (ny : ¬ BTRoot Q e o p y) (nz : ¬ BTRoot Q e o p z) :
    False := by
  have grp := an_group w
  obtain ⟨m,pp⟩ := grp.reversible.toProbeSum.total p p
  have hm := count_add w hp.1 hp.1 pp
  have full : ∃ s, CountRead Q e o (rc_count Q e o) m m s := by
    refine rc_induct hm (fun t => ∃ s, CountRead Q e o (rc_count Q e o) t t s)
      (fun _ to' => ⟨o,count_read_start to' to' am_refl⟩) ?_
    rintro a b ha ⟨s,read⟩ ab
    obtain ⟨v,sb⟩ := grp.reversible.toProbeSum.total s b
    exact ⟨v,count_read_next ha read ab (.inl ⟨rc_succ ha ab,ab,sb⟩)⟩
  obtain ⟨l,read⟩ := full
  obtain ⟨_,k,hd,hk,kp,_,pd,dk⟩ := residue_exists w hy hp.1 hp.2.1
  have ky := residue_add_multiple w hk hp.1 hp.2.1 hd pd (an_swap w dk)
  let V := fun t u => BTLabel Q e o p x t u ∧ Smaller Q e o u p
  have bad : ∀ t, ¬ BTLabel Q e o p x t k := fun _ hit =>
    (bt_label_out w hp hx hy xy ky hit).elim ny nz
  have enough : Smaller Q e o m m := by
    refine (bq_pack (V:=V) w two hp.1 hk pp read ?_ ?_ ?_ ?_).2 kp
    · exact fun _ _ _ _ l r => bt_label_one w hp l.1 r.1 l.2 r.2
    · rintro t u v ⟨hit,a,ha,na,ua⟩ uv
      exact ⟨bt_label_move w hp hit uv,a,ha,na,(ag_rows w uv am_refl am_refl).mp ua⟩
    · intro t ht
      obtain ⟨u,hu,up,hit⟩ := bt_label_all w hp hx pp ht
      exact ⟨u,hu,up,hit,up⟩
    intro u _ _ F sub j s scan
    have pair := bq_few w two scan (fun a b c ha hb hc =>
      bt_label_pair w hp hx px nx (sub a ha).2.1 (sub b hb).2.1 (sub c hc).2.1)
    exact ⟨pair.1,fun uk => pair.2 (fun a _ ha _ =>
      (bad a (bt_label_move w hp (sub a ha).2.1 uk)).elim)⟩
  exact read_no_back w enough ⟨o,rc_null am_refl,(grp.reversible.toProbeSum.zero (ra_origin w) m).2⟩

#print axioms bt_full
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
