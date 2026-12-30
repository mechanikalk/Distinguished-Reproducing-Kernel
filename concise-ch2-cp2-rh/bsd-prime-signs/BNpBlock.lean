import BNpBlockTerm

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

/-- Compare the filtered charge with only the increments of the full
    scan beyond b. The two scans may use different clearings. -/
theorem bnp_block_scan (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F) (data : BOData Q e o G)
    (filter : ∀ d x y, rc_count Q e o d → ¬ SameRow Q d o →
      F d x → G d y → SameRow Q y o ∨ SameRow Q y x)
    (blank : ∀ d y, rc_count Q e o d → ¬ SameRow Q d o →
      Within Q e o d b → G d y → SameRow Q y o)
    (hb : rc_count Q e o b) (nb : ¬ SameRow Q b o)
    (hl : rc_count Q e o l) (hm : rc_count Q e o m)
    (cover : BACovers Q e o n l) (bn : Within Q e o b n)
    (scan : BOScan Q e o (BACharge Q e o F m) o n y)
    (charge : BOScan Q e o (BACharge Q e o G l) o n v) :
    ∃ i r, BOScan Q e o (BACharge Q e o F m) o b i ∧
      rc_count Q e o r ∧ IntrinsicSum Q i r y ∧
      ∃ p q, am_mul Q e o m v p ∧ am_mul Q e o l r q ∧ Within Q e o p q := by
  let R := BACharge Q e o F m
  let S := BACharge Q e o G l
  refine (scan (fun d a => BOScan Q e o R o d a ∧
    (∀ x, Within Q e o b d → Within Q e o d n → BOScan Q e o S o d x →
      ∃ i r, BOScan Q e o R o b i ∧ rc_count Q e o r ∧ IntrinsicSum Q i r a ∧
        ∃ p q, am_mul Q e o m x p ∧ am_mul Q e o l r q ∧ Within Q e o p q)) ?_ ?_).2
    v bn (bo_inside w) charge
  · intro d a do' ao
    refine ⟨bo_start do' ao,?_⟩
    rintro _ ⟨j,hj,bj⟩ _ _
    exact (nb (ro_proper w (roc_nonnegative w hb) (roc_nonnegative w hj)
      ((ag_rows w am_refl am_refl do').mp bj)).1).elim
  intro j d a c hj prev jd step
  have now := bo_next hj prev.1 jd step
  have hd := rc_succ hj jd
  have nd := roc_live w hj jd
  refine ⟨now,?_⟩
  intro x bd dn part
  rcases hs_row_cases w b d with eq|ne
  · have db : Within Q e o d b := ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev eq)⟩
    have xo := bnp_block_zero w blank part db
    exact ⟨c,o,bsp_tail_rename w src now (am_rev eq),rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl,
      o,o,am_move w (am_zero_right w (cd_axis w hm)) am_refl (am_rev xo) am_refl,
      am_zero_right w (cd_axis w hl),bo_inside w⟩
  obtain ⟨j',s,hj',prior,jd',next⟩ := (bo_cases part).resolve_left (fun bad => nd bad.1)
  have old := bsp_tail_rename w data prior (rc_injective w jd' jd am_refl)
  obtain ⟨i,r,read,hr,ir,p,q,ms,lr,pq⟩ := prev.2 s (bqh_back w jd bd ne)
    (within_trans w ⟨e,count_one w,jd⟩ dn) old
  obtain ⟨_,u,full,au⟩ := step.resolve_right (fun no => no.1 (cd_zero w hd am_refl))
  obtain ⟨_,v',hit,sv⟩ := next.resolve_right (fun no => no.1 (cd_zero w hd am_refl))
  obtain ⟨g,ru⟩ := (an_group w).reversible.toProbeSum.total r u
  have hg := count_add w hr full.1 ru
  obtain ⟨h,_,mv⟩ := cd_mul w hm hit.1
  obtain ⟨t,_,lu⟩ := cd_mul w hl full.1
  obtain ⟨z,_,mx⟩ := cd_mul w hm (ba_count w part)
  obtain ⟨k,_,lg⟩ := cd_mul w hl hg
  have ht := bnp_block_term w (fun x y => filter d x y hd nd) hd nd hl hm
    (cover d hd nd dn) full hit mv lu
  exact ⟨i,g,read,hg,az_rotate w ir ru au,z,k,mx,lg,
    bds_harmonic_add w pq ht (ag_distrib w sv ms mv mx) (ag_distrib w ru lr lu lg)⟩

/-- A charge reaching l at scale k cannot lie in the blank prefix.
    The same interval pays at every clearing of the original row. -/
theorem bnp_interval (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F) (data : BOData Q e o G)
    (filter : ∀ d x y, rc_count Q e o d → ¬ SameRow Q d o →
      F d x → G d y → SameRow Q y o ∨ SameRow Q y x)
    (blank : ∀ d y, rc_count Q e o d → ¬ SameRow Q d o →
      Within Q e o d b → G d y → SameRow Q y o)
    (hb : rc_count Q e o b) (nb : ¬ SameRow Q b o) (hn : rc_count Q e o n)
    (hl : rc_count Q e o l) (nl : ¬ SameRow Q l o) (cover : BACovers Q e o n l)
    (charge : BOScan Q e o (BACharge Q e o G l) o n v)
    (hk : rc_count Q e o k) (kv : am_mul Q e o k v c) (lc : Within Q e o l c) :
    BAInterval Q e o F k b n := by
  have bn : Smaller Q e o b n := by
    refine (bds_bound w (.inl hn) hb).resolve_right ?_
    intro elim
    have co := (am_zero w kv).mpr (.inr (bnp_block_zero w blank charge elim))
    obtain ⟨j,hj,lj⟩ := lc
    exact nl (ro_proper w (roc_nonnegative w hl) (roc_nonnegative w hj)
      ((ag_rows w am_refl am_refl co).mp lj)).1
  refine ⟨hn,bn,?_⟩
  intro m y hm scan
  obtain ⟨d,hd,_,bd⟩ := bn
  obtain ⟨i,r,old,hr,ir,p,q,mv,lr,pq⟩ := bnp_block_scan w src data filter blank hb nb
    hl hm cover ⟨d,hd,bd⟩ scan charge
  obtain ⟨s,hs,kr⟩ := cd_mul w hk hr
  obtain ⟨a,_,ml⟩ := cd_mul w hm hl
  obtain ⟨z,_,kp⟩ := cd_mul w hk (count_mul w hm (ba_count w charge) mv)
  obtain ⟨t,_,kq⟩ := cd_mul w hk (count_mul w hl hr lr)
  have az := be_mono w hm lc ml (packet_commute w kv mv kp)
  exact ⟨i,r,s,old,hr,ir,kr,be_order w hl nl hm hs (aq_comm w ml (cd_axis w hl))
    (packet_commute w kr lr kq) (within_trans w az (be_mono w hk pq kp kq))⟩

#print axioms bnp_block_scan
#print axioms bnp_interval
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
