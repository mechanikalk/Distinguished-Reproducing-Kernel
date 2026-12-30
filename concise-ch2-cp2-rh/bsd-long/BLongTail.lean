import BLongBalance
import BLongSquare
import BLongFit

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

/-- A vanishing signed reciprocal mean controls all long
    spacings together. The cutoff is common to every larger square. -/
theorem blong_tail (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (small : BCrSmall Q e o (BSmSize Q e o G))
    (avg : BCnAverage Q e o G) : BLongTail Q e o G := by
  have plus := (an_group w).reversible.toProbeSum.total
  intro k hk nk
  obtain ⟨m,kk⟩ := plus k k
  have hm := count_add w hk hk kk
  have nm : ¬ SameRow Q m o := by
    intro mo
    exact nk (ro_proper w (roc_nonnegative w hk) (roc_nonnegative w hk)
      ((ag_rows w am_refl am_refl mo).mp kk)).1
  obtain ⟨a₁,ha₁,raw⟩ := (bcn_backward w data avg) m hm nm
  obtain ⟨a₂,ha₂,recip⟩ := avg m hm nm
  obtain ⟨a₃,ha₃,price⟩ := small m hm nm
  obtain ⟨b,hb,after⟩ := bb_middle_after w ha₁ ha₂
  obtain ⟨c,hc,both⟩ := bb_middle_after w hb ha₃
  obtain ⟨s,cs⟩ := plus c e
  refine ⟨s,rc_succ hc cs,?_⟩
  intro r n z f' N hr nr sr rr tail kz nn
  obtain ⟨a,ha,ar⟩ := (rc_cases hr).resolve_left nr
  have ca := be_skip w cs ar sr
  have le : Within Q e o a r := ⟨e,count_one w,ar⟩
  have ne := (both r (within_trans w ca le)).2.2
  have na : ¬ SameRow Q a o := fun ao => ne (am_rev ((rc_add_zero w ao).mp (an_swap w ar)))
  obtain ⟨ba,a₃a,_⟩ := both a ca
  obtain ⟨a₁a,a₂a,_⟩ := after a ba
  have hn := count_mul w hr hr rr
  obtain ⟨l,hl,nl,cover⟩ := count_common_multiple w hr
  have sub : BACovers Q e o a l := fun i hi ni ia => cover i hi ni (within_trans w ia le)
  obtain ⟨v',mean⟩ := bcn_average_read w data ha sub
  obtain ⟨y,scan⟩ := bo_exists w (bo_sum_data w data) (rc_null am_refl) ha
  obtain ⟨h,size⟩ := bo_exists w (bmag_size_data w data) (rc_null am_refl) hr
  obtain ⟨j,_,aa⟩ := cd_mul w ha ha
  obtain ⟨q,_,ax⟩ := cd_mul w ha hr
  have jn := within_trans w (be_mono w ha le aa ax)
    (be_mono w hr le (aq_comm w ax (cd_axis w hr)) rr)
  obtain ⟨i,my,_⟩ := am_total w (cd_axis w hm) y
  obtain ⟨i',ma,_⟩ := am_total w (cd_axis w hm) v'
  obtain ⟨i'',mh,_⟩ := am_total w (cd_axis w hm) h
  obtain ⟨l₁,_,la⟩ := cd_mul w hl ha
  obtain ⟨l₂,_,lr⟩ := cd_mul w hl hr
  have boundY := be_extent w jn (raw a y i j ha na a₁a scan my aa)
  have boundA := be_extent w (be_mono w hl le la lr)
    (recip a l v' i' l₁ ha na a₂a hl nl sub mean ma la)
  have boundH := price r h i'' n hr nr (within_trans w a₃a le) size mh rr
  obtain ⟨c',ll⟩ := plus l l
  have hc' := count_add w hl hl ll
  obtain ⟨p,hp,np⟩ := cd_mul w hn hl
  obtain ⟨t,ht,nt⟩ := cd_mul w hn hr
  obtain ⟨g,hg,ng⟩ := cd_mul w hn hc'
  obtain ⟨x,cz,_⟩ := am_total w (cd_axis w hc') z
  obtain ⟨u,py',_⟩ := am_total w (cd_axis w hp) y
  obtain ⟨v,tv,_⟩ := am_total w (cd_axis w ht) v'
  obtain ⟨b',gh,_⟩ := am_total w (cd_axis w hg) h
  obtain ⟨j',xu⟩ := plus x u
  have gap := blong_balance w data ha ar rr hl cover tail scan mean size ll np nt ng cz py' tv gh xu
  have hz := bo_signed w (bl_at_data w (blong_after w hr) data hn) tail
  exact blong_fit w hr hl nl hk hz rr nn ll np nt ng cz py' tv gh xu gap kk my ma mh lr
    boundY boundA boundH kz

#print axioms blong_tail
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
