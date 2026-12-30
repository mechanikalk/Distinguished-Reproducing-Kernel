import BSgReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P G : X → X → Prop}
variable {e o f a b c d g j k l m r u v x y : X}

/-- Scaling a clearing scales the signed sum by the same count.
    The original scan already supplies all the required quotients. -/
theorem bex_mass_scale (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hl : rc_count Q e o l) (hm : rc_count Q e o m) (ml : am_mul Q e o m l k)
    (read : BOScan Q e o (BCnPart Q e o G l) o r v) (mv : am_mul Q e o m v x) :
    BOScan Q e o (BCnPart Q e o G k) o r x := by
  have hr := read (fun i _ => rc_count Q e o i) (fun _ _ io _ => rc_null io)
    (fun _ _ _ _ hi _ step _ => rc_succ hi step)
  refine (bcn_enlarge_scan (F:=BCnPart Q e o G l) (H:=BCnPart Q e o G k)
    w hr hm ?_ read mv).2
  rintro _ _ _ _ _ ⟨b,c,s,t,q,y,db,bc,dc,bs,hq,tq,total,qy⟩ mz
  obtain ⟨p,hp,qm⟩ := cd_mul w hq hm
  have tp := bhc_assoc w tq qm (aq_comm w ml (cd_axis w hl))
  exact ⟨whole_mul w (.inl hq) (bo_signed w (bo_sum_data w data) total) qy,
    b,c,s,t,p,y,db,bc,dc,bs,hp,tp,total,am_compose w (aq_comm w qm (cd_axis w hm)) qy mz⟩

/-- At a common clearing the two sums agree term by term. The product
    of the three consecutive positive rows cancels at each index. -/
theorem bex_mass (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hl : rc_count Q e o l) (hm : rc_count Q e o m)
    (first : BOScan Q e o (BCnPart Q e o G l) o r v)
    (second : BOScan Q e o (BCnPart Q e o G m) o r u)
    (mv : am_mul Q e o m v x) (lu : am_mul Q e o l u y) : SameRow Q x y := by
  obtain ⟨k,_,ml⟩ := cd_mul w hm hl
  have left := bex_mass_scale w data hl hm ml first mv
  have right := bex_mass_scale w data hm hl (aq_comm w ml (cd_axis w hl)) second lu
  refine bo_prefix w am_refl ?_ left right am_refl
  rintro i a _ _ hi ni _ ia ⟨b,c,s,t,q,z,ib,bc,ic,bs,_,tq,iz,qz⟩
    ⟨B,C,S,T,Q',Z,aB,BC,aC,BS,_,TQ,aZ,QZ⟩
  have bB := (an_group w).single ((ag_rows w ia am_refl am_refl).mp ib) aB
  have cC := (an_group w).single ((ag_rows w bB am_refl am_refl).mp bc) BC
  have tT := am_congr w bs BS bB (am_congr w ic aC ia cC)
  have nt := aq_live w bs (roc_live w hi ib) (aq_live w ic ni (roc_live w (rc_succ hi ib) bc))
  have qQ := (am_cancel w nt tq (am_move w TQ (am_rev tT) am_refl am_refl)).mpr am_refl
  exact am_congr w qz QZ qQ ((bo_sum_data w (bo_sum_data w data)).2.2 i a z Z hi ni ia iz aZ)

/-- A nonpositive signed test with offset c times the clearing is
    preserved when the first positive clearing is replaced by another. -/
theorem bex_mass_low (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hl : rc_count Q e o l) (nl : ¬ SameRow Q l o) (hm : rc_count Q e o m)
    (first : BOScan Q e o (BCnPart Q e o G l) o r v)
    (second : BOScan Q e o (BCnPart Q e o G m) o r u)
    (hj : Whole Q e o j) (jv : am_mul Q e o j v a) (ju : am_mul Q e o j u b)
    (four : rc_count Q e o c) (fl : am_mul Q e o c l d) (fm : am_mul Q e o c m g)
    (add1 : IntrinsicSum Q a d x) (add2 : IntrinsicSum Q b g y)
    (low : Within Q e o x o) : Within Q e o y o := by
  obtain ⟨t,mv,_⟩ := am_total w (cd_axis w hm) v
  obtain ⟨_,old,_⟩ := am_total w (cd_axis w hl) u
  have lu := am_move w old am_refl am_refl (am_rev (bex_mass w data hl hm first second mv old))
  obtain ⟨_,jt,_⟩ := am_total w (am_star_axis w (whole_real w hj)) t
  obtain ⟨n,hn,ml⟩ := cd_mul w hm hl
  obtain ⟨_,_,cn⟩ := cd_mul w four hn
  obtain ⟨_,mx,_⟩ := am_total w (cd_axis w hm) x
  obtain ⟨_,ly,_⟩ := am_total w (cd_axis w hl) y
  have left := ag_distrib w add1 (packet_commute w jv mv jt) (packet_commute w fl ml cn) mx
  have right := ag_distrib w add2 (packet_commute w ju lu jt)
    (packet_commute w fm (aq_comm w ml (cd_axis w hl)) cn) ly
  have below := be_mono w hm low (am_move w mx am_refl am_refl ((an_group w).single left right))
    (am_zero_right w (cd_axis w hm))
  rcases whole_add w (whole_mul w hj (bcn_whole w data second) ju)
      (.inl (count_mul w four hm fm)) add2 with hy|⟨h,hh,hy⟩
  · exact be_order w hl nl hy (rc_null am_refl) ly (am_zero_right w (cd_axis w hl)) below
  exact ⟨h,hh,an_swap w hy⟩

#print axioms bex_mass_scale
#print axioms bex_mass
#print axioms bex_mass_low
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
