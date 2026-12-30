import BClReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {f₀ : X}

/-- Equal readings along two prime columns stay equal after a divisor
    pass. At each exponent both scans gain the same signed entry. -/
theorem bpy_balance_pass (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hr : CountPrime Q e o r)
    (src : BOData Q e o F) (out : BOData Q e o H) (one : F e e) (unit : H e e)
    (same : ∀ j c t u v, rpow_at Q e o p j c → rpow_at Q e o r j t →
      F c u → H t v → SameRow Q u v) :
    ∀ k a b x y, rpow_at Q e o p k a → rpow_at Q e o r k b →
      BODiv Q e o F a x → BODiv Q e o H b y → SameRow Q x y := by
  have left := bo_repeat_data w src
  have right := bo_repeat_data w out
  intro k a b x y pa rb ax by'
  refine rpow_induct pa (fun j c => ∀ t u v, rpow_at Q e o r j t →
    BODiv Q e o F c u → BODiv Q e o H t v → SameRow Q u v) ?_ ?_ b x y rb ax by'
  · intro j c jo ce t u v rt cu tv
    have te := (rpow_zero_iff w (cd_axis w hr.1) jo).mp rt
    have eu := left.2.2 e c e u (count_one w) (am_one_live w) (am_rev ce)
      (bo_initial w (cd_self w (count_one w)) one) cu
    have ev := right.2.2 e t e v (count_one w) (am_one_live w) (am_rev te)
      (bo_initial w (cd_self w (count_one w)) unit) tv
    exact am_trans (am_rev eu) ev
  intro i j m c pm ih ij mc t u v rt cu tv
  obtain ⟨n,rn,hn⟩ := bmo_pow w hr.1 (rpow_count pm)
  have nt := (rpow_step w rn ij).mp rt
  have hm := bmo_count w hp.1 pm
  have nm := bmo_live w hp.2.1 pm
  have nn := bmo_live w hr.2.1 rn
  obtain ⟨a,ma⟩ := left.1 m hm nm
  obtain ⟨b,nb⟩ := right.1 n hn nn
  obtain ⟨x,cx⟩ := src.1 c (count_mul w hp.1 hm mc) (aq_live w mc hp.2.1 nm)
  obtain ⟨y,ty⟩ := out.1 t (count_mul w hr.1 hn nt) (aq_live w nt hr.2.1 nn)
  have ab := ih n a b rn ma nb
  have xy := same j c t x y (rpow_succ pm ij mc) rt cx ty
  exact (an_group w).single ((ag_rows w ab xy am_refl).mp (bv_power w src hp pm mc ma cx cu))
    (bv_power w out hr rn nt nb ty tv)

/-- Omitting p leaves the same readings on its entire column as those
    already present on the masked r column of the original layer. -/
theorem bpy_balance_read (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (fp : BUCoeff Q e o A B h p f₀) (hr : CountPrime Q e o r) (cut : CountDvd Q e o r h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (ph : am_mul Q e o p h g) :
    ∃ I, BORepeat Q e o (BUCoeff Q e o A B g) i I ∧
      BOData Q e o I ∧ I e e ∧ BEFilter Q e o p f₀ G I ∧
      ∀ j c t u v, rpow_at Q e o p j c → rpow_at Q e o r j t →
        I c u → G t v → SameRow Q u v := by
  have hh := ((bu_mask w hA hB).2 h mask).1
  have src := bu_reading w hA hB mask
  have law := bu_law w hA hB (count_mul w hp.1 hh ph)
  have out := bu_data w law
  have hf := src.1.2.1 p f₀ hp.1 hp.2.1 fp
  refine (path (fun i H => BOData Q e o H ∧ H e e ∧
    ∃ I, BORepeat Q e o (BUCoeff Q e o A B g) i I ∧
      BOData Q e o I ∧ I e e ∧ BEFilter Q e o p f₀ H I ∧
      ∀ j c t u v, rpow_at Q e o p j c → rpow_at Q e o r j t →
        I c u → H t v → SameRow Q u v) ?_ ?_).2.2
  · intro _ io
    refine ⟨src.1,bu_start am_refl am_refl,BUCoeff Q e o A B g,bo_begin io,out,bu_start am_refl am_refl,
      (be_column w hA hB hh hp keep ph fp).2,?_⟩
    intro j c t u v pc rt cu tv
    rcases rpow_cases pc with ⟨jo,ce⟩|⟨k,a,pa,kj,ac⟩
    · have te := (rpow_zero_iff w (cd_axis w hr.1) jo).mp rt
      have eu := out.2.2 e c e u (count_one w) (am_one_live w) (am_rev ce)
        (bu_start am_refl am_refl) cu
      have ev := src.1.2.2 e t e v (count_one w) (am_one_live w) (am_rev te)
        (bu_start am_refl am_refl) tv
      exact am_trans (am_rev eu) ev
    obtain ⟨b,rb,hb⟩ := bmo_pow w hr.1 (rpow_count pa)
    have uo := bu_omit w law hp ⟨h,hh,ph⟩ ⟨a,bmo_count w hp.1 pa,ac⟩ cu
    have vo := (src.2.1 r hr).2 cut t v ⟨b,hb,(rpow_step w rb kj).mp rt⟩ tv
    exact am_trans uo (am_rev vo)
  rintro _ _ H ⟨data,one,I,prev,other,unit,rel,same⟩ step
  exact ⟨bo_repeat_data w data,bo_initial w (cd_self w (count_one w)) one,
    BODiv Q e o I,bo_more prev step,bo_repeat_data w other,bo_initial w (cd_self w (count_one w)) unit,
    be_pass w data other hp.1 hp.2.1 hf rel,bpy_balance_pass w hp hr other data unit one same⟩

/-- At each depth the three terms on the retained column reproduce the
    reading on the omitted column at the same highest exponent. -/
theorem bpy_full (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (fp : BUCoeff Q e o A B h p f₀) (hr : CountPrime Q e o r)
    (cut : CountDvd Q e o r h) (pp : am_mul Q e o p p d) (rr : am_mul Q e o r r l)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (pa : rpow_at Q e o p k a) (rb : rpow_at Q e o r k b)
    (da : am_mul Q e o d a c) (db : am_mul Q e o l b t)
    (am : am_mul Q e o p a m) (ax : G a x) (mv : G m v) (cy : G c y) (dz : G t z) :
    BEEq Q e o p f₀ y v x z := by
  obtain ⟨g,_,ph⟩ := cd_mul w hp.1 ((bu_mask w hA hB).2 h mask).1
  obtain ⟨I,_,out,_,rel,same⟩ := bpy_balance_read w hA hB mask hp keep fp hr cut path ph
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨j,kj⟩ := plus k e
  obtain ⟨s,js⟩ := plus j e
  obtain ⟨n,_,bn⟩ := cd_mul w hr.1 (bmo_count w hr.1 rb)
  have mc := bhc_assoc w pp am da
  have pc := rpow_succ (rpow_succ pa kj am) js mc
  have rt := rpow_succ (rpow_succ rb kj bn) js (bhc_assoc w rr bn db)
  have hc := bmo_count w hp.1 pc
  have nc := bmo_live w hp.2.1 pc
  obtain ⟨u,cu⟩ := out.1 c hc nc
  have ha := bmo_count w hp.1 pa
  have hm := count_mul w hp.1 ha am
  have eq := rel c y v x u hc nc cy (.inl ⟨m,hm,mc,mv⟩)
    (.inl ⟨m,hm,mc,.inl ⟨a,ha,am,ax⟩⟩) cu
  exact be_scan_move w eq am_refl am_refl am_refl (same s c t u z pc rt cu dz)

/-- A blank retained prime removes the middle term exactly. -/
theorem bpy_balance (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (blank : BUCoeff Q e o A B h p o) (hr : CountPrime Q e o r)
    (cut : CountDvd Q e o r h) (pp : am_mul Q e o p p d) (rr : am_mul Q e o r r l)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (pa : rpow_at Q e o p k a) (rb : rpow_at Q e o r k b)
    (da : am_mul Q e o d a c) (db : am_mul Q e o l b t)
    (ax : G a x) (cy : G c y) (dz : G t z) :
    ∃ u, am_mul Q e o p x u ∧ IntrinsicSum Q u y z := by
  obtain ⟨m,hm,am⟩ := cd_mul w hp.1 (bmo_count w hp.1 pa)
  obtain ⟨v,mv⟩ := (bo_layer w (bu_reading w hA hB mask).1 path).2.1 m hm
    (aq_live w am hp.2.1 (bmo_live w hp.2.1 pa))
  obtain ⟨u,q,s,px,ov,yu,zq⟩ := bpy_full w hA hB mask hp keep blank hr cut pp rr
    path pa rb da db am ax mv cy dz
  have zs := (rc_add_zero w ((am_zero w ov).mpr (.inl am_refl))).mp zq
  exact ⟨u,px,(ag_rows w am_refl am_refl zs).mpr (an_swap w yu)⟩

#print axioms bpy_balance_pass
#print axioms bpy_balance_read
#print axioms bpy_full
#print axioms bpy_balance
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
