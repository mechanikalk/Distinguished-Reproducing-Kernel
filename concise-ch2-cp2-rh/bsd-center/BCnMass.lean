import BCnBase

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P G : X → X → Prop}
variable {e o f n l : X}

/-- One multiple of all the consecutive triple products through n. -/
def BCnCovers (Q : X → X → Prop) (e o n l : X) : Prop :=
  ∀ d b c u v, rc_count Q e o d → ¬ SameRow Q d o → Within Q e o d n →
    IntrinsicSum Q d e b → IntrinsicSum Q b e c → am_mul Q e o d c u →
    am_mul Q e o b u v → CountDvd Q e o v l

/-- The double total at d, scaled by the quotient of l by d(d+1)(d+2). -/
def BCnPart (Q : X → X → Prop) (e o : X) (G : X → X → Prop) (l d x : X) : Prop :=
  ∃ b c u v q y, IntrinsicSum Q d e b ∧ IntrinsicSum Q b e c ∧
    am_mul Q e o d c u ∧ am_mul Q e o b u v ∧ rc_count Q e o q ∧
    am_mul Q e o v q l ∧ BOTotal Q e o G d y ∧ am_mul Q e o q y x

/-- The three factors separately divide the same multiple through n+2.
    Its cube therefore covers the products, even at repeated factors. -/
theorem bcn_mass_cover (w : rw_marked Q e o f M D P) (hn : rc_count Q e o n) :
    ∃ l, rc_count Q e o l ∧ ¬ SameRow Q l o ∧ BCnCovers Q e o n l := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨i,ni⟩ := plus n e
  obtain ⟨j,ij⟩ := plus i e
  obtain ⟨m,hm,nm,all⟩ := count_common_multiple w (rc_succ (rc_succ hn ni) ij)
  obtain ⟨t,ht,mm⟩ := cd_mul w hm hm
  obtain ⟨l,hl,mt⟩ := cd_mul w hm ht
  refine ⟨l,hl,aq_live w mt nm (aq_live w mm nm nm),?_⟩
  intro d b c u v hd nd dn db bc dc bu
  have hb := rc_succ hd db
  have bi := bds_harmonic_add w dn (bo_inside w) db ni
  have cj := bds_harmonic_add w bi (bo_inside w) bc ij
  have bj := within_trans w bi ⟨e,count_one w,ij⟩
  obtain ⟨x,hx,dx⟩ := all d hd nd (within_trans w ⟨e,count_one w,db⟩ bj)
  obtain ⟨y,hy,by'⟩ := all b hb (roc_live w hd db) bj
  obtain ⟨z,hz,cz⟩ := all c (rc_succ hb bc) (roc_live w hb bc) cj
  obtain ⟨p,hp,xz⟩ := cd_mul w hx hz
  obtain ⟨q,hq,yp⟩ := cd_mul w hy hp
  exact ⟨q,hq,aq_quad w by' (aq_quad w dx cz dc xz mm) bu yp mt⟩

theorem bcn_mass_read (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hn : rc_count Q e o n) (cover : BCnCovers Q e o n l) :
    ∃ s, BOScan Q e o (BCnPart Q e o G l) o n s := by
  have plus := (an_group w).reversible.toProbeSum.total
  refine rc_induct hn (fun i => Within Q e o i n →
    ∃ s, BOScan Q e o (BCnPart Q e o G l) o i s) ?_ ?_ (bo_inside w)
  · exact fun _ io _ => ⟨o,bo_start io am_refl⟩
  intro i d hi ih id' dn
  obtain ⟨r,prev⟩ := ih (within_trans w ⟨e,count_one w,id'⟩ dn)
  have hd := rc_succ hi id'
  have nd := roc_live w hi id'
  obtain ⟨b,db⟩ := plus d e
  obtain ⟨c,bc⟩ := plus b e
  have hb := rc_succ hd db
  obtain ⟨u,hu,dc⟩ := cd_mul w hd (rc_succ hb bc)
  obtain ⟨v,_,bu⟩ := cd_mul w hb hu
  obtain ⟨q,hq,vq⟩ := cover d b c u v hd nd dn db bc dc bu
  obtain ⟨y,total⟩ := (bo_sum_data w (bo_sum_data w data)).1 d hd nd
  obtain ⟨x,qy,_⟩ := am_total w (cd_axis w hq) y
  obtain ⟨s,rx⟩ := plus r x
  exact ⟨s,bo_next hi prev id' (.inl ⟨cd_zero w hd am_refl,x,
    ⟨b,c,u,v,q,y,db,bc,dc,bu,hq,vq,total,qy⟩,rx⟩)⟩

theorem bcn_mass (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hn : rc_count Q e o n) :
    ∃ l s, rc_count Q e o l ∧ ¬ SameRow Q l o ∧ BCnCovers Q e o n l ∧
      BOScan Q e o (BCnPart Q e o G l) o n s := by
  obtain ⟨l,hl,nl,cover⟩ := bcn_mass_cover w hn
  obtain ⟨s,read⟩ := bcn_mass_read w data hn cover
  exact ⟨l,s,hl,nl,cover,read⟩

#print axioms BCnCovers
#print axioms BCnPart
#print axioms bcn_mass_cover
#print axioms bcn_mass_read
#print axioms bcn_mass
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
