import BCeReturn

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

/-- Each magnified total through n fits the same box of radius a n².
    The first i terms therefore fit the box of radius i times a n². -/
theorem bhs_sum (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (ha : rc_count Q e o a) (hk : rc_count Q e o k)
    (nn : am_mul Q e o n n s) (ns : am_mul Q e o n s t) (at' : am_mul Q e o a t b)
    (bound : ∀ d g, rc_count Q e o d → ¬ SameRow Q d o → Within Q e o d n →
      BOTotal Q e o G d g → BEBox Q e o k a d g)
    (read : BOScan Q e o (BOTotal Q e o G) o n u) (ku : am_mul Q e o k u y) :
    Box Q e o y b := by
  obtain ⟨c,hc,ac⟩ := cd_mul w ha (count_mul w hn hn nn)
  refine read (fun i v => ∀ x r, Within Q e o i n → am_mul Q e o k v x →
    am_mul Q e o i c r → Box Q e o x r) ?_ ?_ y b (bo_inside w) ku (packet_commute w ac ns at')
  · intro i v io vo x r _ kv ic
    have xo := (am_zero w kv).mpr (.inr vo)
    have ro := (am_zero w ic).mpr (.inl io)
    exact ⟨r,rc_null ro,bo_inside w,.inl (am_trans xo (am_rev ro))⟩
  intro i d v z hi prev id step x r dn kz dc
  have hd := rc_succ hi id
  obtain ⟨_,g,dg,vg⟩ := step.resolve_right (fun no => no.1 (cd_zero w hd am_refl))
  obtain ⟨l,kv,_⟩ := am_total w (cd_axis w hk) v
  obtain ⟨m,_,ic⟩ := cd_mul w hi hc
  obtain ⟨q,h,j,kg,dd,ah,box⟩ := bound d g hd (roc_live w hi id) dn dg
  have before := prev l m (within_trans w ⟨e,count_one w,id⟩ dn) kv ic
  have here := be_extent w (be_mono w ha (be_both w hd hn dn dd nn) ah ac) box
  exact be_plus w before here (ag_distrib w vg kv kg kz)
    (ad_right w (an_group w) id ic am_one_left dc)

/-- The unit excludes no prime. At unit spacing the same harmonic
    bound thus covers the full next divisor pass on the same prefix. -/
theorem bhs_next (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (all : BIvAll Q e o G j) :
    BIvRate Q e o (BODiv Q e o G) j := by
  have he := count_one w
  have ne := am_one_live w
  have ones := ba_ones w
  have rough := bsp_rough_data w ones he ne
  have pass := bds_data w rough data
  have stride := bk_stride w pass he ne
  have agree : BOAgree Q e o (BODiv Q e o G)
      (BDsPass Q e o (BSpRough Q e o e (BAOnes Q e)) G) := by
    intro i x y hi ni div hit
    obtain ⟨z,line⟩ := (bds_data w ones data).1 i hi ni
    refine am_trans (am_rev (ba_fold_column w data hi ni (bo_inside w) line div))
      (bds_change w rough data ?_ i z y hi ni line hit)
    rintro d a b _ _ ae (⟨no,_⟩|⟨_,be⟩)
    · exact (no (bsp_avoid_unit w d)).elim
    exact am_trans ae (am_rev be)
  intro m hm nm
  obtain ⟨b,hb,bnd⟩ := all m hm nm
  refine ⟨b,hb,?_⟩
  intro N l h u v k hN bN full lu hv um n y hn nn lim total
  obtain ⟨z,obs⟩ := (bk_at_data w pass hn).1 e he ne
  have yz : SameRow Q y z := by
    refine bk_total_prefix w stride ?_ total obs
    intro i a c hi ni _ div read
    obtain ⟨d,hit⟩ := pass.1 i hi ni
    exact am_trans (agree i a d hi ni div hit)
      (stride.2.2 i i d c hi ni am_refl (.inl ⟨i,hi,am_one_left,hit⟩) read)
  exact bnd N l h u v k hN bN full lu hv um n y hn nn lim e e he ne he ne
    (ba_fold_move w obs (am_rev yz))

#print axioms bhs_sum
#print axioms bhs_next
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
