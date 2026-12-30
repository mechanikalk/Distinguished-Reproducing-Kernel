import BWsPrefix1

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


/-- If twice the signed sum does not exceed the positive sum, then
    twice the deficit covers the latter after clearing. Cancel the
    positive sum in the prime-power bound. -/
theorem bws_prefix_low (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e p)
    (hl : rc_count Q e o l) (nl : ¬ SameRow Q l o) (hv : rc_count Q e o v)
    (le : Within Q e o l u) (lu : am_mul Q e o l u r)
    (ls : am_mul Q e o l s b) (bc : IntrinsicSum Q b c r)
    (uv : am_mul Q e o u v z) (cz : Within Q e o c z)
    (ps : am_mul Q e o p s d) (low : Within Q e o d u)
    (pv : am_mul Q e o p v y) : Within Q e o l y := by
  obtain ⟨i,hi,li⟩ := le
  have hu := count_add w hl hi li
  have nu : ¬ SameRow Q u o := fun uo => nl (ro_proper w (roc_nonnegative w hl)
    (roc_nonnegative w hi) ((ag_rows w am_refl am_refl uo).mp li)).1
  obtain ⟨a,ld,_⟩ := am_total w (cd_axis w hl) d
  have bb := ag_distrib w (ad_right w (an_group w) two am_one_left am_one_left ps) ls ls ld
  obtain ⟨j,hj,aj⟩ := be_mono w hl low ld lu
  have before : Within Q e o b c := ⟨j,hj,an_swap w (az_difference w aj bc bb)⟩
  have hy := count_mul w (rc_succ (count_one w) two) hv pv
  obtain ⟨m,_,uy⟩ := cd_mul w hu hy
  have zz := ag_distrib w (ad_right w (an_group w) two am_one_left am_one_left pv) uv uv uy
  exact be_order w hu nu hl hy (aq_comm w lu (cd_axis w hu)) uy
    (bds_harmonic_add w (within_trans w before cz) cz bc zz)

/-- On the same prefix, either the prime powers supply at least
    half a unit of negative charge, or the signed sum is nonnegative
    and four times that sum covers the entire magnitude. -/
theorem bws_prefix (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (one : F e e) (fac : BBFactors Q e o F)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (hl : rc_count Q e o l) (nl : ¬ SameRow Q l o) (cover : BACovers Q e o n l)
    (scan : BOScan Q e o (BSpSlice Q e o (BSpRough Q e o t F) l) o n s)
    (size : BOScan Q e o (BNpPart Q e o (BSmSize Q e o (BSpRough Q e o t F)) l) o n a)
    (two : IntrinsicSum Q e e p) (four : IntrinsicSum Q p p q)
    (qs : am_mul Q e o q s x) :
    (∃ v y, BOScan Q e o (BACharge Q e o (BNpOnly Q e o (BSpRough Q e o t F)) l) o n v ∧
      am_mul Q e o p v y ∧ Within Q e o l y) ∨
    (rc_count Q e o s ∧ Within Q e o a x) := by
  obtain ⟨u,v,r,b,c,z,part,charge,le,lu,ls,bc,uv,cz⟩ :=
    bnp_balance w data one fac ht nt hn nn hl cover scan
  obtain ⟨m,uu,sa⟩ := bws_prefix_sum w (bsp_rough_data w data ht nt) hl scan part size
  have hu := (biv_seen w part (fun _ _ _ _ _ => bnp_count w)).1
  have ha := (biv_seen w size (fun _ _ _ _ _ => bnp_count w)).1
  have hs := bpo_diff w (.inl (count_add w hu hu uu)) (.inl ha) sa
  have hp := rc_succ (count_one w) two
  obtain ⟨d,ps,_⟩ := am_total w (cd_axis w hp) s
  rcases bsp_compare w hu (whole_mul w (.inl hp) hs ps) with ud|⟨j,hj,_,dj⟩
  · have hd : rc_count Q e o d := by
      obtain ⟨k,hk,uk⟩ := ud
      exact count_add w hu hk uk
    have pos : rc_count Q e o s := by
      rcases hs with pos|⟨k,hk,ks⟩
      · exact pos
      obtain ⟨g,hg,pk⟩ := cd_mul w hp hk
      have gd := ag_distrib w ks pk ps (am_zero_right w (cd_axis w hp))
      have do' := (ro_proper w (roc_nonnegative w hg) (roc_nonnegative w hd) gd).2
      exact rc_null (((am_zero w ps).mp do').resolve_left (ri_two_live w two))
    have dd := ad_right w (an_group w) four ps ps qs
    exact .inr ⟨pos,within_trans w ⟨s,pos,an_swap w sa⟩ (bds_harmonic_add w ud ud uu dd)⟩
  have hv := ba_count w charge
  obtain ⟨y,_,pv⟩ := cd_mul w hp hv
  exact .inl ⟨v,y,charge,pv,bws_prefix_low w two hl nl hv le lu ls bc uv cz ps ⟨j,hj,dj⟩ pv⟩

#print axioms bws_prefix_low
#print axioms bws_prefix
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
