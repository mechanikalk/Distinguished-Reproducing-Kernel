import AbcGroupHeight

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f n k : X}

/-- A bound on each row gives a common bound through any count.
    Each successor adds just the bound for the new final row. -/
theorem abc_finite_bound (w : rw_marked Q e o f M D P) (hn : rc_count Q e o n)
    (R : X → X → Prop)
    (localBound : ∀ i, rc_count Q e o i →
      ∃ h, rc_count Q e o h ∧ (¬ SameRow Q h o) ∧
        ∀ j c, SameRow Q j i → R j c → Within Q e o c h) :
    ∃ h, rc_count Q e o h ∧ (¬ SameRow Q h o) ∧
      ∀ j c, rc_count Q e o j → Within Q e o j n → R j c → Within Q e o c h := by
  refine rc_induct hn (fun i => ∃ h, rc_count Q e o h ∧ (¬ SameRow Q h o) ∧
    ∀ j c, rc_count Q e o j → Within Q e o j i → R j c → Within Q e o c h) ?_ ?_
  · intro i io
    obtain ⟨h,hh,nh,atRow⟩ := localBound i (rc_null io)
    refine ⟨h,hh,nh,?_⟩
    intro j c hj ji
    have ij : Within Q e o i j := ⟨j,hj,an_swap w ((rc_add_zero w io).mpr am_refl)⟩
    exact atRow j c (count_bound_antisymm w ji ij)
  rintro i k hi ⟨a,ha,na,prev⟩ ik
  obtain ⟨b,hb,_,last⟩ := localBound k (rc_succ hi ik)
  obtain ⟨h,ab⟩ := (an_group w).reversible.toProbeSum.total a b
  have nh : ¬ SameRow Q h o := fun ho => na (ro_proper w
    (roc_nonnegative w ha) (roc_nonnegative w hb) ((ag_rows w am_refl am_refl ho).mp ab)).1
  refine ⟨h,count_add w ha hb ab,nh,?_⟩
  intro j c hj jk r
  rcases odd_upper w ik jk with ji|same
  · exact within_trans w (prev j c hj ji r) ⟨b,hb,ab⟩
  exact within_trans w (last j c same r) ⟨a,ha,an_swap w ab⟩

/-- Bound the three indices through n and then the length through k.
    At each stage the earlier rows may still have arbitrary representatives. -/
theorem abc_finite_four (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (hn : rc_count Q e o n)
    (R : X → X → X → X → X → Prop)
    (each : ∀ l x y z, rc_count Q e o l → rc_count Q e o x →
      rc_count Q e o y → rc_count Q e o z →
      ∃ h, rc_count Q e o h ∧ (¬ SameRow Q h o) ∧
        ∀ a b d t c, SameRow Q a l → SameRow Q b x → SameRow Q d y →
          SameRow Q t z → R a b d t c → Within Q e o c h) :
    ∃ h, rc_count Q e o h ∧ (¬ SameRow Q h o) ∧
      ∀ l x y z c, rc_count Q e o l → rc_count Q e o x → rc_count Q e o y →
        rc_count Q e o z → Within Q e o l k → Within Q e o x n →
        Within Q e o y n → Within Q e o z n → R l x y z c → Within Q e o c h := by
  let lengths := fun a c => ∃ b d t, rc_count Q e o b ∧ rc_count Q e o d ∧
    rc_count Q e o t ∧ Within Q e o b n ∧ Within Q e o d n ∧ Within Q e o t n ∧ R a b d t c
  have byLength : ∀ l, rc_count Q e o l →
      ∃ h, rc_count Q e o h ∧ (¬ SameRow Q h o) ∧
        ∀ a c, SameRow Q a l → lengths a c → Within Q e o c h := by
    intro l hl
    let first := fun b c => ∃ a d t, SameRow Q a l ∧ rc_count Q e o d ∧
      rc_count Q e o t ∧ Within Q e o d n ∧ Within Q e o t n ∧ R a b d t c
    have byFirst : ∀ x, rc_count Q e o x →
        ∃ h, rc_count Q e o h ∧ (¬ SameRow Q h o) ∧
          ∀ b c, SameRow Q b x → first b c → Within Q e o c h := by
      intro x hx
      let second := fun d c => ∃ a b t, SameRow Q a l ∧ SameRow Q b x ∧
        rc_count Q e o t ∧ Within Q e o t n ∧ R a b d t c
      have bySecond : ∀ y, rc_count Q e o y →
          ∃ h, rc_count Q e o h ∧ (¬ SameRow Q h o) ∧
            ∀ d c, SameRow Q d y → second d c → Within Q e o c h := by
        intro y hy
        let third := fun t c => ∃ a b d, SameRow Q a l ∧ SameRow Q b x ∧
          SameRow Q d y ∧ R a b d t c
        have byThird : ∀ z, rc_count Q e o z →
            ∃ h, rc_count Q e o h ∧ (¬ SameRow Q h o) ∧
              ∀ t c, SameRow Q t z → third t c → Within Q e o c h := by
          intro z hz
          obtain ⟨h,hh,nh,bound⟩ := each l x y z hl hx hy hz
          refine ⟨h,hh,nh,?_⟩
          rintro t c tz ⟨a,b,d,al,bx,dy,r⟩
          exact bound a b d t c al bx dy tz r
        obtain ⟨h,hh,nh,bound⟩ := abc_finite_bound w hn third byThird
        refine ⟨h,hh,nh,?_⟩
        rintro d c dy ⟨a,b,t,al,bx,ht,tn,r⟩
        exact bound t c ht tn ⟨a,b,d,al,bx,dy,r⟩
      obtain ⟨h,hh,nh,bound⟩ := abc_finite_bound w hn second bySecond
      refine ⟨h,hh,nh,?_⟩
      rintro b c bx ⟨a,d,t,al,hd,ht,dn,tn,r⟩
      exact bound d c hd dn ⟨a,b,t,al,bx,ht,tn,r⟩
    obtain ⟨h,hh,nh,bound⟩ := abc_finite_bound w hn first byFirst
    refine ⟨h,hh,nh,?_⟩
    rintro a c al ⟨b,d,t,hb,hd,ht,bn,dn,tn,r⟩
    exact bound b c hb bn ⟨a,d,t,al,hd,ht,dn,tn,r⟩
  obtain ⟨h,hh,nh,bound⟩ := abc_finite_bound w hk lengths byLength
  refine ⟨h,hh,nh,?_⟩
  intro l x y z c hl hx hy hz lk xn yn zn r
  exact bound l c hl lk ⟨x,y,z,hx,hy,hz,xn,yn,zn,r⟩

#print axioms abc_finite_bound
#print axioms abc_finite_four
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
