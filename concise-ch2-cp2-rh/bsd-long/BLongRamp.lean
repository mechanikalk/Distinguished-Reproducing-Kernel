import BMagReturn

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
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- At position d in the scan through r, the entry occurs once
    for each earlier prefix ending at or after d. -/
def BLongRamp (Q : X → X → Prop) (e o : X) (G : X → X → Prop) (r d z : X) : Prop :=
  ∃ i a, rc_count Q e o i ∧ IntrinsicSum Q d i r ∧ G d a ∧ am_mul Q e o i a z

/-- Increasing the last index by one adds the unweighted scan.
    The two scans need only agree on entries they actually read. -/
theorem blong_raise (w : rw_marked Q e o f M D P)
    (agree : ∀ i j x y, rc_count Q e o i → ¬ SameRow Q i o → SameRow Q i j →
      G i x → G j y → SameRow Q x y)
    (br : IntrinsicSum Q b e r)
    (old : BOScan Q e o (BLongRamp Q e o G b) o n x)
    (read : BOScan Q e o G o n y) (xy : IntrinsicSum Q x y z) :
    BOScan Q e o (BLongRamp Q e o G r) o n z := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  refine old (fun j u => ∀ h v t, BOScan Q e o G o h v → SameRow Q j h →
    IntrinsicSum Q u v t → BOScan Q e o (BLongRamp Q e o G r) o j t)
    ?_ ?_ n y z read am_refl xy
  · intro j u jo uo h v t scan jh uv
    have vo := bk_empty w (am_trans (am_rev jh) jo) scan
    exact bo_start jo (am_trans (am_rev ((rc_add_zero w vo).mp uv)) uo)
  intro j d u s hj ih jd step h v t scan dh sv
  have hd := rc_succ hj jd
  have nd := roc_live w hj jd
  obtain ⟨hit,p,⟨i,a,hi,di,da,ia⟩,up⟩ :=
    step.resolve_right (fun miss => miss.1 (cd_zero w hd am_refl))
  obtain ⟨k,c,hk,prev,kh,add⟩ := (bo_cases scan).resolve_left
    (fun zero => nd (am_trans dh zero.1))
  obtain ⟨_,g,hg,cg⟩ := add.resolve_right
    (fun miss => miss.1 (cd_zero w (rc_succ hk kh) am_refl))
  have ca := (ag_rows w am_refl (agree d h a g hd nd dh da hg) am_refl).mpr cg
  obtain ⟨q,uc⟩ := plus u c
  have prior := ih k c q prev (rc_injective w jd kh dh) uc
  obtain ⟨l,il⟩ := plus i e
  obtain ⟨m,la,_⟩ := am_total w (cd_axis w (rc_succ hi il)) a
  have pa := ad_right w grp il ia am_one_left la
  exact bo_next hj prior jd (.inl ⟨hit,m,⟨l,a,rc_succ hi il,az_rotate w di il br,da,la⟩,
    bp_grid w up ca sv uc pa⟩)

/-- Appending the new endpoint contributes zero. All other entries
    are already supplied by the double total itself. -/
theorem blong_ramp_local (w : rw_marked Q e o f M D P)
    (agree : ∀ i j x y, rc_count Q e o i → ¬ SameRow Q i o → SameRow Q i j →
      G i x → G j y → SameRow Q x y)
    (ha : rc_count Q e o a) (ar : IntrinsicSum Q a e r)
    (last : ∃ y, G r y) (total : BOTotal Q e o G a t) :
    BOScan Q e o (BLongRamp Q e o G r) o r t := by
  refine total (fun d s => ∀ b, rc_count Q e o d → IntrinsicSum Q d e b →
    (∃ y, G b y) → BOScan Q e o (BLongRamp Q e o G b) o b s)
    ?_ ?_ r ha ar last
  · rintro d s do' so b hd db ⟨y,by'⟩
    exact bo_next hd (bo_start do' so) db (.inl ⟨cd_zero w (rc_succ hd db) am_refl,o,
      ⟨o,y,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl,by',am_zero_left⟩,
      (rc_add_zero w am_refl).mpr am_refl⟩)
  rintro j d u s hj ih jd step b hd db ⟨y,by'⟩
  obtain ⟨_,x,scan,ux⟩ := step.resolve_right (fun miss => miss.1 (cd_zero w hd am_refl))
  obtain ⟨_,_,_,_,_,add⟩ := (bo_cases scan).resolve_left (fun zero => roc_live w hj jd zero.1)
  obtain ⟨_,g,dg,_⟩ := add.resolve_right (fun miss => miss.1 (cd_zero w hd am_refl))
  have prev := blong_raise w agree db (ih d hj jd ⟨g,dg⟩) scan ux
  exact bo_next hd prev db (.inl ⟨cd_zero w (rc_succ hd db) am_refl,o,
    ⟨o,y,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl,by',am_zero_left⟩,
    (rc_add_zero w am_refl).mpr am_refl⟩)

/-- Replace the double total through the predecessor of r by one
    scan through r with weight r minus the current index. -/
theorem blong_ramp (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (ha : rc_count Q e o a) (ar : IntrinsicSum Q a e r)
    (total : BOTotal Q e o G a t) :
    BOScan Q e o (BLongRamp Q e o G r) o r t :=
  blong_ramp_local w data.2.2 ha ar (data.1 r (rc_succ ha ar) (roc_live w ha ar)) total

/-- For a cleared reciprocal scan, only the endpoint still needs
    its quotient. All the earlier quotients occur in the total. -/
theorem blong_mean (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (ha : rc_count Q e o a) (ar : IntrinsicSum Q a e r)
    (hl : rc_count Q e o l) (cover : BACovers Q e o r l)
    (total : BOTotal Q e o (BSpSlice Q e o G l) a t) :
    BOScan Q e o (BLongRamp Q e o (BSpSlice Q e o G l) r) o r t := by
  refine blong_ramp_local w ?_ ha ar ?_ total
  · rintro i j x y hi ni ij ⟨q,u,_,iq,iu,qu⟩ ⟨p,v,_,jp,jv,pv⟩
    have uv := data.2.2 i j u v hi ni ij iu jv
    obtain ⟨z,lu,_⟩ := am_total w (cd_axis w hl) u
    have ix := bhc_assoc w iq qu lu
    have jy := bhc_assoc w jp pv (am_move w lu am_refl uv am_refl)
    exact (am_cancel w ni ix (am_move w jy (am_rev ij) am_refl am_refl)).mpr am_refl
  have hr := rc_succ ha ar
  have nr := roc_live w ha ar
  obtain ⟨q,hq,rq⟩ := cover r hr nr (bo_inside w)
  obtain ⟨g,rg⟩ := data.1 r hr nr
  obtain ⟨z,qg,_⟩ := am_total w (cd_axis w hq) g
  exact ⟨z,q,g,hq,rq,rg,qg⟩

#print axioms BLongRamp
#print axioms blong_raise
#print axioms blong_ramp_local
#print axioms blong_ramp
#print axioms blong_mean
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
