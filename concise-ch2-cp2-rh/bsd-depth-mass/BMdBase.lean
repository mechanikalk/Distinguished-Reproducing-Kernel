import BPyReturn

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

/-- Compare the old reciprocal scans on surviving positions. The unit
    row runs to x and the magnitude row to x², with one clearing. -/
def BMdAt (Q : X → X → Prop) (e o : X) (G : X → X → Prop) (j l t x : X) : Prop :=
  ∀ m r u v s, am_mul Q e o x x m → rc_count Q e o r → BACovers Q e o m r →
    BOScan Q e o (BNpPart Q e o (BSpRough Q e o t (BAOnes Q e)) r) o x u →
    BOScan Q e o (BNpPart Q e o (BSpRough Q e o t (BSmSize Q e o G)) r) o m v →
    IntrinsicSum Q j l s →
    ∃ a b, am_mul Q e o j u a ∧ am_mul Q e o s v b ∧ Within Q e o a b

/-- When the exception covers all primes through the endpoint,
    only the unit can contribute on the left. -/
theorem bmd_base (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (unit : G e e)
    (hj : rc_count Q e o j) (hl : rc_count Q e o l)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (cover : ∀ p, CountPrime Q e o p → Within Q e o p j → CountDvd Q e o p t)
    (hx : rc_count Q e o x) (xj : Within Q e o x j) : BMdAt Q e o G j l t x := by
  intro m r u v s xx hr all src dst jl
  have he := count_one w
  have ne := am_one_live w
  have xm := count_square_bound w hx xx
  have left := bsp_rough_data w (ba_ones w) ht nt
  have right := bsp_rough_data w (bmag_size_data w data) ht nt
  have lp := bnp_part w left hr
  have rp := bnp_part w right hr
  have hu := (biv_seen w src (fun _ _ _ _ _ => bnp_count w)).1
  have hv := (biv_seen w dst (fun _ _ _ _ _ => bnp_count w)).1
  obtain ⟨a,_,ju⟩ := cd_mul w hj hu
  obtain ⟨b,_,sv⟩ := cd_mul w (count_add w hj hl jl) hv
  obtain ⟨c,_,jv⟩ := cd_mul w hj hv
  have cv := be_mono w hv ⟨l,hl,jl⟩ (aq_comm w jv (cd_axis w hv)) (aq_comm w sv (cd_axis w hv))
  refine ⟨a,b,ju,sv,within_trans w (be_mono w hj ?_ ju jv) cv⟩
  refine bmag_pack w (R := SameRow Q) lp rp (fun _ _ _ _ => bnp_count w) src dst ?_
    (fun _ _ _ _ ia jb ab => am_trans ia (am_trans ab (am_rev jb)))
  intro i y hi ni ix iy
  have im := within_trans w ix xm
  refine ⟨i,hi,ni,im,am_refl,?_⟩
  intro z iz
  have pos : ∀ i u, rc_count Q e o i → ¬ SameRow Q i o →
      BSpRough Q e o t (BAOnes Q e) i u → rc_count Q e o u := by
    rintro _ _ _ _ (⟨_,uo⟩|⟨_,ue⟩)
    · exact rc_null uo
    exact count_move w he (am_rev ue)
  have pos' : ∀ i u, rc_count Q e o i → ¬ SameRow Q i o →
      BSpRough Q e o t (BSmSize Q e o G) i u → rc_count Q e o u := by
    rintro _ _ _ _ (⟨_,uo⟩|⟨_,hit⟩)
    · exact rc_null uo
    exact hit.1
  obtain ⟨hy,u',read,rule⟩ := bmag_rule w left pos hr
    (n := x) (fun _ ha na ax => all _ ha na (within_trans w ax xm)) i y hi ni ix iy
  obtain ⟨hz,v',read',rule'⟩ := bmag_rule w right pos' hr all i z hi ni im iz
  have same : SameRow Q u' v' := by
    rcases read with ⟨miss,uo⟩|⟨keep,ue⟩
    · exact am_trans uo (am_rev (read'.resolve_right (fun h => miss h.1)).2)
    have ie := (hs_row_cases w i e).resolve_right (by
      intro no
      obtain ⟨p,hp,pi⟩ := count_prime_factor w hi ni no
      exact keep p hp pi (cover p hp
        (within_trans w (divisor_within w hp.1 ni pi) (within_trans w ix xj))))
    have ev := right.2.2 e i e v' he ne (am_rev ie)
      (bsp_rough_one w ht nt ⟨he,e,unit,.inl am_refl⟩) read'
    exact am_trans ue ev
  obtain ⟨k,ru,_⟩ := am_total w (cd_axis w hr) u'
  have yz := (am_cancel w ni (rule k ru)
    (rule' k (am_move w ru am_refl same am_refl))).mpr am_refl
  exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr yz⟩

#print axioms BMdAt
#print axioms bmd_base
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
