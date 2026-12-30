import BLWeight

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop}

theorem bl_before (w : rw_marked Q e o f M D P)
    (ix : Within Q e o i x) (xn : IntrinsicSum Q x e n) : Smaller Q e o i n := by
  obtain ⟨d,hd,id'⟩ := ix
  obtain ⟨r,dr⟩ := (an_group w).reversible.toProbeSum.total d e
  exact ⟨r,rc_succ hd dr,roc_live w hd dr,az_rotate w id' dr xn⟩

/-- Every positive index has a signed weight. No division by a
    reading of F is needed. -/
theorem bl_supply (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) :
    ∃ v, BLWeight Q e o F n v ∧ Whole Q e o v := by
  have grp := an_group w
  refine row_count_descent w (fun x => ¬ SameRow Q x o →
    ∃ v, BLWeight Q e o F x v ∧ Whole Q e o v) ?_ hn nn
  intro x hx ih nx
  obtain ⟨a,ha,ax⟩ := (rc_cases hx).resolve_left nx
  have col := bk_column w data hx nx
  have read : ∃ s, BOScan Q e o (fun m u => BLTerm Q e o F (BLWeight Q e o F) m x u) o a s ∧
      Whole Q e o s := by
    refine rc_induct ha (fun b => Within Q e o b a → ∃ s,
      BOScan Q e o (fun m u => BLTerm Q e o F (BLWeight Q e o F) m x u) o b s ∧
      Whole Q e o s) ?_ ?_ (bo_inside w)
    · exact fun _ bo _ => ⟨o,bo_start bo am_refl,.inl (rc_null am_refl)⟩
    intro i j hi prev ij ja
    have hj := rc_succ hi ij
    have nj := roc_live w hi ij
    obtain ⟨s,scan,hs⟩ := prev (within_trans w ⟨e,count_one w,ij⟩ ja)
    obtain ⟨r,weight,hr⟩ := ih j hj (bl_before w ja ax) nj
    obtain ⟨t,stride⟩ := col.1 j hj nj
    obtain ⟨u,rt,_⟩ := am_total w (am_star_axis w (whole_real w hr)) t
    obtain ⟨v,su⟩ := grp.reversible.toProbeSum.total s u
    exact ⟨v,bo_next hi scan ij (.inl ⟨cd_zero w hj am_refl,u,⟨r,t,weight,stride,rt⟩,su⟩),
      whole_add w hs (whole_mul w hr (col.2.1 j t hj nj stride) rt) su⟩
  obtain ⟨s,scan,hs⟩ := read
  obtain ⟨v,sv⟩ := grp.reversible.onto s x
  refine ⟨v,bl_take ha ax scan sv,?_⟩
  obtain ⟨z,sz,_⟩ := grp.inverse s
  have xz := ro_back w (an_swap w sv) sz
  rcases hs with h|⟨b,hb,bs⟩
  · exact whole_sub w hx h sz xz
  have zb := an_unique w sz (an_swap w bs)
  exact .inl (count_add w hx (count_move w hb (am_rev zb)) xz)

#print axioms bl_before
#print axioms bl_supply
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
