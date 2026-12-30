import BMcChoose

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s k : X} {F : X → X → Prop}

/-- Each positive input has a reading. Comparing it to the origin
    tests all readings at that input and at every equal row. -/
theorem bxy_blank (w : rw_marked Q e o f M D P) (data : BOData Q e o F) :
    BFsTest Q e o (fun n => ∀ v, F n v → SameRow Q v o) := by
  constructor
  · intro n hn nn
    obtain ⟨x,nx⟩ := data.1 n hn nn
    rcases hs_row_cases w x o with xo|ne
    · exact .inl (fun v nv => am_trans (data.2.2 n n v x hn nn am_refl nv nx) xo)
    exact .inr (fun yes => ne (yes x nx))
  intro n m hn nn nm
  obtain ⟨x,nx⟩ := data.1 n hn nn
  obtain ⟨y,my⟩ := data.1 m (count_move w hn nm) (fun mo => nn (am_trans nm mo))
  exact ⟨fun yes v mv => am_trans (am_rev (data.2.2 n m x v hn nn nm nx mv)) (yes x nx),
    fun yes v nv => am_trans (data.2.2 n m v y hn nn nm nv my) (yes y my)⟩

/-- Split one period according to the original row's zero test. One
    factor retains the requested saving and all its prime entries
    have the same zero status, even when the period has repeated primes. -/
theorem bxy_period (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o) (hk : rc_count Q e o k) :
    ∃ t m z, rc_count Q e o t ∧ ¬ SameRow Q t o ∧ rc_count Q e o m ∧ ¬ SameRow Q m o ∧
      BOScan Q e o (BSpRough Q e o t (BAOnes Q e)) o t m ∧ am_mul Q e o k m z ∧
      Within Q e o z t ∧ BSpAvoid Q e o s t ∧
      ((∀ p, CountPrime Q e o p → CountDvd Q e o p t → ∀ v, F p v → ¬ SameRow Q v o) ∨
       (∀ p, CountPrime Q e o p → CountDvd Q e o p t → ∀ v, F p v → SameRow Q v o)) := by
  have test := bxy_blank w data
  have out := bfs_keep w (ba_ones w) test
  have pick : ∀ p, CountPrime Q e o p →
      (∀ v, F p v → ¬ SameRow Q v o) ∨
      (∀ v, BFsKeep Q o (fun n => ∀ x, F n x → SameRow Q x o) (BAOnes Q e) p v →
        ¬ SameRow Q v o) := by
    intro p hp
    rcases test.1 p hp.1 hp.2.1 with yes|no
    · refine .inr ?_
      rintro v (⟨_,ve⟩|⟨miss,_⟩) vo
      · exact am_one_live w (am_trans (am_rev ve) vo)
      exact miss yes
    exact .inl (fun v pv vo => no (fun x px =>
      am_trans (data.2.2 p p x v hp.1 hp.2.1 am_refl px pv) vo))
  obtain ⟨l,hl,kk⟩ := cd_mul w hk hk
  obtain ⟨t,m,z,ht,nt,clean,scan,lm,zt⟩ := bmc_period w hs ns hl
  obtain ⟨a,b,x,y,ha,na,hb,nb,ab,xy,left,right,g,h⟩ :=
    bmc_split w data out pick ht nt m scan
  obtain ⟨hx,nx⟩ := bge_scan w ha na left
  obtain ⟨hy,ny⟩ := bge_scan w hb nb right
  obtain ⟨u,hu,kx⟩ := cd_mul w hk hx
  rcases bsp_compare w hu (.inl ha) with ua|⟨c,hc,_,ac⟩
  · exact ⟨a,x,u,ha,na,hx,nx,left,kx,ua,
      fun p hp pa => clean p hp (cd_trans w pa ⟨b,hb,ab⟩),.inl g⟩
  obtain ⟨v,hv,ky⟩ := cd_mul w hk hy
  obtain ⟨d,_,av⟩ := cd_mul w ha hv
  have uv := bop_grid w kk xy kx ky lm
  have dz := be_mono w hv ⟨c,hc,ac⟩ (aq_comm w av (cd_axis w hv)) (aq_comm w uv (cd_axis w hv))
  refine ⟨b,y,v,hb,nb,hy,ny,right,ky,be_order w ha na hv hb av ab (within_trans w dz zt),
    fun p hp pb => clean p hp (cd_trans w pb ⟨a,ha,aq_comm w ab (cd_axis w hb)⟩),.inr ?_⟩
  intro p hp pb
  exact (test.1 p hp.1 hp.2.1).resolve_right (fun no =>
    h p hp pb o (.inr ⟨no,am_refl⟩) am_refl)

#print axioms bxy_blank
#print axioms bxy_period
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
