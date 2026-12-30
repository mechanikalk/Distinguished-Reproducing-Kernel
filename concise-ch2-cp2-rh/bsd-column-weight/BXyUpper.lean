import BXyUpperMass
import BHsMean

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P G : X → X → Prop}
variable {e o f a i k l m n p s u y z : X}

/-- The mean identity reads the same signed total at n as its boundary.
    Absorb its clearing into that term before comparing the two parts. -/
theorem bxy_upper_mean (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (two : IntrinsicSum Q e e i) (four : am_mul Q e o i i p) (eight : am_mul Q e o p i m)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (hl : rc_count Q e o l) (hy : rc_count Q e o y)
    (mass : BOScan Q e o (BCnPart Q e o G l) o n s)
    (mean : BOTotal Q e o (BSpSlice Q e o G l) n a)
    (cost : ∀ v, am_mul Q e o m s v → Box Q e o v y)
    (last : ∀ x r, BOTotal Q e o G n x → am_mul Q e o l x r → BEBox Q e o i y n r)
    (ny : am_mul Q e o n y z) : Box Q e o a z := by
  have plus := (an_group w).reversible.toProbeSum.total
  have he := count_one w
  have hi := rc_succ he two
  have hm := count_mul w (count_mul w hi hi four) hi eight
  have ha := (bcn_enlarge w data hn hl he
    (show am_mul Q e o e l l from am_one_left) mean
    (show am_mul Q e o e a a from am_one_left)).1
  obtain ⟨b,nb⟩ := plus n e
  obtain ⟨c,bc⟩ := plus b e
  have hb := rc_succ hn nb
  have hc := rc_succ hb bc
  obtain ⟨t,ss⟩ := plus s s
  obtain ⟨U,bt,_⟩ := am_total w (cd_axis w hb) t
  obtain ⟨V,ca,_⟩ := am_total w (cd_axis w hc) a
  obtain ⟨Y,cu,_⟩ := am_total w (cd_axis w hc) U
  obtain ⟨x,total⟩ := bo_exists w (bo_sum_data w data) (rc_null am_refl) hn
  obtain ⟨r,lx,_⟩ := am_total w (cd_axis w hl) x
  have eq := bcn_mean w data hn nn hl mass mean total nb bc ss bt ca cu lx
  obtain ⟨T,it,_⟩ := am_total w (cd_axis w hi) U
  obtain ⟨v,ms,_⟩ := am_total w (cd_axis w hm) s
  have yn := aq_comm w ny (cd_axis w hy)
  have lead := bcn_lead w two four hn nn nb hy hi eight (bcn_whole w data mass)
    ss bt it ms yn (cost v ms)
  exact bhs_end w hn he hy nb bc two he (am_one_right w (cd_axis w hi)) ha am_one_left
    ca cu am_one_left eq (am_one_right w (cd_axis w hy)) yn it lead (last x r total lx)

/-- Choose d = 8(k+1) before the endpoint and the clearing. The input
    estimate is needed only through n, including the last term. -/
theorem bxy_upper (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hk : rc_count Q e o k) :
    ∃ d, rc_count Q e o d ∧ ¬ SameRow Q d o ∧
      ∀ n l u a y z, rc_count Q e o n → ¬ SameRow Q n o → BXqBudget Q e o G n k →
        rc_count Q e o l → BACovers Q e o n l → BCnCovers Q e o n l →
        BOScan Q e o (BNpPart Q e o (BAOnes Q e) l) o n u →
        BOTotal Q e o (BSpSlice Q e o G l) n a →
        am_mul Q e o d u y → am_mul Q e o n y z → Within Q e o a z := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨i,two⟩ := plus e e
  have hi := rc_succ (count_one w) two
  have ni := ri_two_live w two
  obtain ⟨p,hp,four⟩ := cd_mul w hi hi
  have np := aq_live w four ni ni
  obtain ⟨m,hm,eight⟩ := cd_mul w hp hi
  obtain ⟨j,kj⟩ := plus k e
  have hj := rc_succ hk kj
  have le : Within Q e o k j := ⟨e,count_one w,kj⟩
  obtain ⟨d,hd,mj⟩ := cd_mul w hm hj
  refine ⟨d,hd,aq_live w mj (aq_live w eight np ni) (roc_live w hk kj),?_⟩
  intro n l u a y z hn nn budget hl cover triple scan mean du ny
  have first : BNpPart Q e o (BAOnes Q e) l e l :=
    .inr ⟨l,e,hl,am_one_left,am_refl,.inl ⟨count_one w,am_one_right w (cd_axis w hl)⟩⟩
  have lu := bnp_sum_hit w (bnp_part w (ba_ones w) hl) (fun _ _ _ _ => bnp_count w)
    hn scan (count_one w) (am_one_live w) (be_pos w hn nn) first
  have hu := (biv_seen w scan (fun _ _ _ _ _ => bnp_count w)).1
  obtain ⟨s,mass⟩ := bcn_mass_read w data hn triple
  refine bk_upper w (bxy_upper_mean w data two four eight hn nn hl (count_mul w hd hu du)
    mass mean ?_ ?_ ny)
  · intro v ms
    obtain ⟨r,_,ju⟩ := cd_mul w hj hu
    have larger : BXqBudget Q e o G n j :=
      fun i x hi ni lim read => be_more w hi le (budget i x hi ni lim read)
    exact bq_box_mul w (be_self w hm) (bxy_upper_mass w hj larger hl cover scan mass ju)
      ms (bhc_assoc w mj ju du)
  intro x r total lx
  have ie := am_one_right w (cd_axis w hi)
  have im := be_mono w hi (be_pos w hp np) ie (aq_comm w eight (cd_axis w hi))
  obtain ⟨v,hv,ik⟩ := cd_mul w hi hk
  obtain ⟨t,_,lv⟩ := cd_mul w hl hv
  have vd := bmo_mul w hi hj im le ik mj
  have ty := bmo_mul w hv hu vd lu (aq_comm w lv (cd_axis w hv)) du
  exact be_more w hn ty (be_times w (be_self w hl) lx lv
    (be_extend w hi ie ik (budget n x hn nn (bo_inside w) total)))

#print axioms bxy_upper_mean
#print axioms bxy_upper
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
