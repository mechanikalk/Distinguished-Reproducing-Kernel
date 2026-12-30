import BDsAt
import BDsSplit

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

/-- Only a surviving spacing incurs a charge. Spacing one has
    already been removed from the left scan. -/
theorem bds_charge (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hk : Whole Q e o k) (hc : rc_count Q e o c) (hr : rc_count Q e o r)
    (hn : rc_count Q e o n) (cover : BACovers Q e o r t)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (term : BLRest Q e o F (BSpRough Q e o t (BAOnes Q e)) n m u)
    (entry : BSpRough Q e o t (BAOnes Q e) m v)
    (cn : am_mul Q e o c n l) (ku : am_mul Q e o k u x) (lv : am_mul Q e o l v y) :
    BDsHigh Q e o F r n k c ∨ Within Q e o x y := by
  have hv : rc_count Q e o v := by
    rcases entry with ⟨_,vo⟩|⟨_,ve⟩
    · exact rc_null vo
    exact count_move w (count_one w) (am_rev ve)
  have blank : SameRow Q u o → Within Q e o x y := fun uo =>
    ⟨y,count_mul w (count_mul w hc hn cn) hv lv,
      an_swap w ((rc_add_zero w ((am_zero w ku).mpr (.inr uo))).mpr am_refl)⟩
  rcases term with ⟨_,uo⟩|⟨ne,a,b,ma,read,ab⟩
  · exact .inr (blank uo)
  rcases ma with ⟨_,ao⟩|⟨keep,ae⟩
  · exact .inr (blank ((am_zero w ab).mpr (.inl ao)))
  have ve := (entry.resolve_left (fun h => h.1 keep)).2
  have ub := am_congr w ab am_one_left ae am_refl
  have yl := am_congr w lv (am_one_right w (ad_axis w lv)) am_refl ve
  exact bds_at w data hk hc hr hn hm nm (bds_beyond w hr cover hm nm ne keep)
    read (am_move w ku am_refl ub am_refl) (am_move w cn am_refl am_refl (am_rev yl))

/-- Sum the actual number of retained spacings. The first alternative
    exhibits a signed total at one of the interpolation endpoints. -/
theorem bds_cost (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hk : Whole Q e o k) (hc : rc_count Q e o c) (hr : rc_count Q e o r)
    (hn : rc_count Q e o n) (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (cover : BACovers Q e o r t)
    (rest : BOScan Q e o (BLRest Q e o F (BSpRough Q e o t (BAOnes Q e)) n) o i u)
    (cnt : BOScan Q e o (BSpRough Q e o t (BAOnes Q e)) o i v)
    (cn : am_mul Q e o c n l) (ku : am_mul Q e o k u x) (lv : am_mul Q e o l v y) :
    BDsHigh Q e o F r n k c ∨ Within Q e o x y := by
  have rough := bsp_rough_data w (ba_ones w) ht nt
  have ak := am_star_axis w (whole_real w hk)
  have al := cd_axis w (count_mul w hc hn cn)
  refine rest (fun d a => ∀ b x y, BOScan Q e o (BSpRough Q e o t (BAOnes Q e)) o d b →
    am_mul Q e o k a x → am_mul Q e o l b y → BDsHigh Q e o F r n k c ∨ Within Q e o x y)
    ?_ ?_ v x y cnt ku lv
  · intro d a d0 a0 b x y scan ka lb
    have x0 := (am_zero w ka).mpr (.inr a0)
    have y0 := (am_zero w lb).mpr (.inr (bk_empty w d0 scan))
    exact .inr ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_trans x0 (am_rev y0))⟩
  intro d m a A hd prev dm step B X' Y' scan kA lB
  have hm := rc_succ hd dm
  have nm := roc_live w hd dm
  obtain ⟨_,s,term,sa⟩ := step.resolve_right (fun no => no.1 (cd_zero w hm am_refl))
  obtain ⟨b,old⟩ := bo_exists w rough (rc_null am_refl) hd
  obtain ⟨z,mz⟩ := rough.1 m hm nm
  obtain ⟨p,ka,_⟩ := am_total w ak a
  obtain ⟨q,lb,_⟩ := am_total w al b
  obtain ⟨j,ks,_⟩ := am_total w ak s
  obtain ⟨g,lz,_⟩ := am_total w al z
  rcases prev b p q old ka lb with high|pq
  · exact .inl high
  rcases bds_charge w data hk hc hr hn cover hm nm term mz cn ks lz with high|jg
  · exact .inl high
  exact .inr (bds_harmonic_add w pq jg (ag_distrib w sa ka ks kA)
    (ag_distrib w (bk_next w rough hd dm old mz scan) lb lz lB))

#print axioms bds_charge
#print axioms bds_cost
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
