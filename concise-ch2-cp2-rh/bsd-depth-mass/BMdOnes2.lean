import BMdOnes1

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

/-- Add three readings at once through the common covered endpoint.
    All three start with a zero partial sum. -/
theorem bmd_ones_add (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (extra : BOData Q e o H)
    (hp : rc_count Q e o p)
    (rule : ∀ d a b c m n, rc_count Q e o d → ¬ SameRow Q d o → Within Q e o d x →
      F d a → G d b → H d c → am_mul Q e o p b m → am_mul Q e o p a n → IntrinsicSum Q m c n)
    (left : BOScan Q e o F o x u) (right : BOScan Q e o G o x v)
    (stride : BOScan Q e o H o x b)
    (pv : am_mul Q e o p v m) (pu : am_mul Q e o p u n) : IntrinsicSum Q m b n := by
  have plus := (an_group w).reversible.toProbeSum.total
  have rp := cd_axis w hp
  have eq : ∃ z q i j, BOScan Q e o G o x z ∧ BOScan Q e o H o x q ∧
      am_mul Q e o p z i ∧ am_mul Q e o p u j ∧ IntrinsicSum Q i q j := by
    refine left (fun d a => Within Q e o d x → ∃ z q i j,
      BOScan Q e o G o d z ∧ BOScan Q e o H o d q ∧
      am_mul Q e o p z i ∧ am_mul Q e o p a j ∧ IntrinsicSum Q i q j)
      ?_ ?_ (bo_inside w)
    · intro d a do' ao _
      exact ⟨o,o,o,o,bo_start do' am_refl,bo_start do' am_refl,am_zero_right w rp,
        am_move w (am_zero_right w rp) am_refl (am_rev ao) am_refl,
        (rc_add_zero w am_refl).mpr am_refl⟩
    intro r d a y hr ih rd step dx
    obtain ⟨z,q,i,j,gz,hq,pz,pa,iq⟩ := ih (within_trans w ⟨e,count_one w,rd⟩ dx)
    have hd := rc_succ hr rd
    have nd := roc_live w hr rd
    obtain ⟨dvd,l,fl,al⟩ := step.resolve_right (fun skip => skip.1 (cd_zero w hd am_refl))
    obtain ⟨s,gs⟩ := data.1 d hd nd
    obtain ⟨t,ht⟩ := extra.1 d hd nd
    obtain ⟨c,zs⟩ := plus z s
    obtain ⟨k,qt⟩ := plus q t
    obtain ⟨S,ps,_⟩ := am_total w rp s
    obtain ⟨L₁,pl,_⟩ := am_total w rp l
    obtain ⟨U,pc,_⟩ := am_total w rp c
    obtain ⟨V,py,_⟩ := am_total w rp y
    have st := rule d l s t S L₁ hd nd dx fl gs ht ps pl
    exact ⟨c,k,U,V,bo_next hr gz rd (.inl ⟨dvd,s,gs,zs⟩),
      bo_next hr hq rd (.inl ⟨dvd,t,ht,qt⟩),pc,py,
      bp_grid w iq st (ag_distrib w al pa pl py) (ag_distrib w zs pz ps pc) qt⟩
  obtain ⟨z,q,i,j,gz,hq,pz,pu',iq⟩ := eq
  have zv := bo_prefix w am_refl (fun _ _ _ _ hd nd _ => data.2.2 _ _ _ _ hd nd) gz right am_refl
  have qb := bo_prefix w am_refl (fun _ _ _ _ hd nd _ => extra.2.2 _ _ _ _ hd nd) hq stride am_refl
  exact (ag_rows w (am_congr w pz pv am_refl zv) qb (am_congr w pu' pu am_refl am_refl)).mp iq

/-- At x the exact loss of p times the cleared prefix is the old
    prefix through the quotient of x by p. -/
theorem bmd_ones_floor (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hp : CountPrime Q e o p) (pt : am_mul Q e o p t g) (miss : ¬ CountDvd Q e o p t)
    (hl : rc_count Q e o l) (hx : rc_count Q e o x) (cover : BACovers Q e o x l)
    (left : BOScan Q e o (BNpPart Q e o (BSpRough Q e o t (BAOnes Q e)) l) o x u)
    (right : BOScan Q e o (BNpPart Q e o (BSpRough Q e o g (BAOnes Q e)) l) o x v) :
    ∃ y b a m n, rc_count Q e o y ∧ am_mul Q e o p y a ∧ Within Q e o a x ∧
      Within Q e o y x ∧ BOScan Q e o (BNpPart Q e o (BSpRough Q e o t (BAOnes Q e)) l) o y b ∧
      Within Q e o b u ∧ am_mul Q e o p v m ∧ am_mul Q e o p u n ∧ IntrinsicSum Q m b n := by
  have src := bnp_part w (bsp_rough_data w (ba_ones w) ht nt) hl
  have out := bnp_part w (bsp_rough_data w (ba_ones w)
    (count_mul w hp.1 ht pt) (aq_live w pt hp.2.1 nt)) hl
  have stride := bk_stride w src hp.1 hp.2.1
  obtain ⟨_,total⟩ := bo_exists w (bo_sum_data w stride) (rc_null am_refl) hx
  obtain ⟨_,y,r,_,_,_,_,_,_,b,_,_,⟨hy,hr,_,a,py,ar⟩,_,_,_,_,_,first,scan,_⟩ :=
    bk_interpolate w src hp.1 hp.2.1 hx total
  have ax : Within Q e o a x := ⟨r,hr,ar⟩
  have yx := within_trans w (be_mono w hy (be_pos w hp.1 hp.2.1)
    (am_one_right w (cd_axis w hy)) (aq_comm w py (cd_axis w hy))) ax
  have bu := (bsz_flat_mono w src (fun _ _ _ _ hit => bnp_count w hit) hy hx yx first left).2
  obtain ⟨m,pv,_⟩ := am_total w (cd_axis w hp.1) v
  obtain ⟨n,pu,_⟩ := am_total w (cd_axis w hp.1) u
  refine ⟨y,b,a,m,n,hy,py,ax,yx,first,bu,pv,pu,?_⟩
  exact bmd_ones_add w out stride hp.1
    (fun _ _ _ _ _ _ => bmd_ones_term w ht nt hp pt miss hl cover) left right scan pv pu

#print axioms bmd_ones_add
#print axioms bmd_ones_floor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
