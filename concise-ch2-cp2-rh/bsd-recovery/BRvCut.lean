import BMoReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f r : X} {F G : X → X → Prop}

/-- Keep the double total through r, then read the blank row. -/
def BRvCut (Q : X → X → Prop) (e o : X) (G : X → X → Prop) (r : X)
    (H : X → X → Prop) : Prop :=
  ∀ d x y, rc_count Q e o d → BOTotal Q e o G d x → BOTotal Q e o H d y →
    (Within Q e o d r → SameRow Q y x) ∧ (Smaller Q e o r d → SameRow Q y o)

/-- Prepend a blank at zero and take successive differences.
    Summing these differences recovers every positive reading. -/
theorem brv_cut_diff (w : rw_marked Q e o f M D P) (data : BOData Q e o F) :
    ∃ H, BOData Q e o H ∧ BOAgree Q e o (BOScan Q e o H o) F := by
  let A := fun n x => (SameRow Q n o ∧ SameRow Q x o) ∨ (¬ SameRow Q n o ∧ F n x)
  have same : ∀ a b x y, rc_count Q e o a → SameRow Q a b → A a x → A b y → SameRow Q x y := by
    rintro a b x y ha ab (⟨ao,xo⟩|⟨na,ax⟩) (⟨bo,yo⟩|⟨nb,by'⟩)
    · exact am_trans xo (am_rev yo)
    · exact (nb (am_trans (am_rev ab) ao)).elim
    · exact (na (am_trans ab bo)).elim
    exact data.2.2 a b x y ha na ab ax by'
  let H := fun n z => ∃ a x y, rc_count Q e o a ∧ IntrinsicSum Q a e n ∧
    A a x ∧ F n y ∧ IntrinsicSum Q x z y
  have grp := an_group w
  have out : BOData Q e o H := by
    refine ⟨?_,?_,?_⟩
    · intro n hn nn
      obtain ⟨a,ha,an'⟩ := (rc_cases hn).resolve_left nn
      have old : ∃ x, A a x := by
        rcases hs_row_cases w a o with ao|na
        · exact ⟨o,.inl ⟨ao,am_refl⟩⟩
        obtain ⟨x,ax⟩ := data.1 a ha na
        exact ⟨x,.inr ⟨na,ax⟩⟩
      obtain ⟨x,ax⟩ := old
      obtain ⟨y,ny⟩ := data.1 n hn nn
      obtain ⟨z,xz⟩ := grp.reversible.onto x y
      exact ⟨z,a,x,y,ha,an',ax,ny,xz⟩
    · rintro n z hn nn ⟨a,x,y,ha,_,ax,ny,xz⟩
      have hx : Whole Q e o x := by
        rcases ax with ⟨_,xo⟩|⟨na,hit⟩
        · exact .inl (rc_null xo)
        exact data.2.1 a x ha na hit
      obtain ⟨u,xu⟩ := grp.reversible.onto x o
      exact whole_add w (whole_neg w hx xu) (data.2.1 n y hn nn ny)
        (az_rotate w (an_swap w xu) xz (grp.reversible.toProbeSum.zero (ra_origin w) z).1)
    rintro n m z v hn nn nm ⟨a,x,y,ha,an',ax,ny,xz⟩ ⟨b,s,t,_,bm,bs,mt,sv⟩
    have xs := same a b x s ha (rc_injective w an' bm nm) ax bs
    exact grp.cancel ((ag_rows w xs am_refl (data.2.2 n m y t hn nn nm ny mt)).mp xz)
      sv am_refl
  refine ⟨H,out,?_⟩
  intro n u y hn nn scan ny
  have recover : ∃ x, A n x ∧ SameRow Q u x := by
    refine scan (fun a t => ∃ x, A a x ∧ SameRow Q t x)
      (fun _ _ ao to' => ⟨o,.inl ⟨ao,am_refl⟩,to'⟩) ?_
    rintro a b t v ha ⟨p,ap,tp⟩ ab step
    obtain ⟨_,z,⟨c,x,q,_,cb,cx,bq,xz⟩,tz⟩ :=
      step.resolve_right (fun no => no.1 (cd_zero w (rc_succ ha ab) am_refl))
    have tx := am_trans tp (same a c p x ha (rc_injective w ab cb am_refl) ap cx)
    exact ⟨q,.inr ⟨roc_live w ha ab,bq⟩,grp.single ((ag_rows w tx am_refl am_refl).mp tz) xz⟩
  obtain ⟨x,nx,ux⟩ := recover
  exact am_trans ux (same n n x y hn am_refl nx (.inr ⟨nn,ny⟩))

/-- Cutting the totals and differencing twice produces a signed row.
    The cut is inclusive and can be taken at zero. -/
theorem brv_cut (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hr : rc_count Q e o r) : ∃ H, BOData Q e o H ∧ BRvCut Q e o G r H := by
  let C := fun d x => (Within Q e o d r ∧ BOTotal Q e o G d x) ∨
    (Smaller Q e o r d ∧ SameRow Q x o)
  have totals := bo_sum_data w (bo_sum_data w data)
  have out : BOData Q e o C := by
    refine ⟨?_,?_,?_⟩
    · intro d hd nd
      rcases bds_bound w (.inl hd) hr with rd|dr
      · exact ⟨o,.inr ⟨rd,am_refl⟩⟩
      obtain ⟨x,dx⟩ := totals.1 d hd nd
      exact ⟨x,.inl ⟨dr,dx⟩⟩
    · rintro d x hd nd (⟨_,dx⟩|⟨_,xo⟩)
      · exact totals.2.1 d x hd nd dx
      exact .inl (rc_null xo)
    rintro d a x y hd nd da (⟨dr,dx⟩|⟨rd,xo⟩) (⟨ar,ay⟩|⟨ra,yo⟩)
    · exact totals.2.2 d a x y hd nd da dx ay
    · obtain ⟨i,hi,ni,ri⟩ := ra
      exact (read_no_back w ⟨i,hi,ni,(ag_rows w am_refl am_refl (am_rev da)).mp ri⟩ dr).elim
    · obtain ⟨i,hi,ni,ri⟩ := rd
      exact (read_no_back w ⟨i,hi,ni,(ag_rows w am_refl am_refl da).mp ri⟩ ar).elim
    exact am_trans xo (am_rev yo)
  obtain ⟨J,aux,first⟩ := brv_cut_diff w out
  obtain ⟨H,src,second⟩ := brv_cut_diff w aux
  refine ⟨H,src,?_⟩
  intro d x y hd dx dy
  rcases hs_row_cases w d o with blank|nd
  · have yo := bk_empty w blank dy
    exact ⟨fun _ => am_trans yo (am_rev (bk_empty w blank dx)),fun _ => yo⟩
  obtain ⟨u,du⟩ := bo_exists w aux (rc_null am_refl) hd
  have yu := bo_forward w aux second dy du
  exact ⟨fun dr => am_trans yu (first d u x hd nd du (.inl ⟨dr,dx⟩)),
    fun rd => am_trans yu (first d u o hd nd du (.inr ⟨rd,am_refl⟩))⟩

#print axioms BRvCut
#print axioms brv_cut_diff
#print axioms brv_cut
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
