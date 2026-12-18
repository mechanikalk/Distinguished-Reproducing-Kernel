import RHReachJoint


set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}


/-- A single occupied test lets us recover membership of a direction
    from its double negation by deciding contact at that test. -/
theorem single_stable (sym : ∀ x y, Q x y → Q y x)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (sj : Q s j)
    (nn : ¬ ¬ Contact.A Q l s) : Contact.A Q l s := by
  rcases reach_contact sym resolve j l with lj|no
  · left
    apply reach_stable sym resolve
    intro neq
    exact nn (fun a => a.elim neq (fun off => off ⟨j,lj,sj⟩))
  right
  intro together
  exact nn (fun a => a.elim (fun row => no ((row j).mp sj)) (fun off => off together))

/-- With the two direction labels fixed, silence pulls back twice.
    Neither transfer produces a witness by double-negation elimination. -/
theorem single_pull (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧
      ∀ x u v l m, ContactPath Q a k x u → ContactPath Q a k x v →
        (¬ ∃ j, Contact.A Q l j ∧ Contact.A Q m j ∧ Q u j ∧ Q v j) →
        ¬ ∃ i, Contact.A Q l i ∧ Contact.A Q m i ∧ Q x i)
    (same : ∀ i, Contact.A Q i x ↔ Contact.A Q i y) (xt : Q x t) (ys : Q y s)
    (lt : Contact.A Q l t) (mt : Contact.A Q m t) :
    ¬ ¬ ∃ r, Contact.A Q l r ∧ Contact.A Q m r ∧ Q y r := by
  intro none
  rcases (same x).mp (.inl am_refl) with row|off
  · exact none ⟨t,lt,mt,(row t).mpr xt⟩
  obtain ⟨a,xa,keep⟩ := gap y x s t ys xt (fun ⟨j,yj,xj⟩ => off ⟨j,xj,yj⟩)
  have dir (i : X) := (xa.1 i).symm.trans (same i)
  have ay : ContactPath Q a y a y := by
    rcases xa.2 with ⟨zero,_⟩|⟨z,b,⟨_,u,v,au,_,uv,yv,_⟩,_⟩
    · exact (zero t xt).elim
    have one : SharedContact Q a y a y :=
      ⟨(dir a).mp (.inl am_refl),u,v,au,au,uv,yv,yv⟩
    exact ⟨dir,.inr ⟨a,y,one,one⟩⟩
  apply keep x a a l m xa xa _ ⟨t,lt,mt,xt⟩
  rintro ⟨j,lj,mj,aj,_⟩
  apply keep a y y l m ay ay _ ⟨j,lj,mj,aj⟩
  rintro ⟨r,lr,mr,yr,_⟩
  exact none ⟨r,lr,mr,yr⟩

/-- One fixed label is the test at the destination. Any hit on
    that direction must be that test up to row equality. -/
theorem single_test (sym : ∀ x y, Q x y → Q y x)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧
      ∀ x u v l m, ContactPath Q a k x u → ContactPath Q a k x v →
        (¬ ∃ j, Contact.A Q l j ∧ Contact.A Q m j ∧ Q u j ∧ Q v j) →
        ¬ ∃ i, Contact.A Q l i ∧ Contact.A Q m i ∧ Q x i)
    (same : ∀ i, Contact.A Q i x ↔ Contact.A Q i y) (xt : Q x t) (ys : Q y s)
    (ts : Contact.A Q t s) (lt : Contact.A Q l t) : Contact.A Q l s := by
  apply single_stable sym resolve (sym _ _ ys)
  intro miss
  apply single_pull gap same xt ys lt (local_incidence ts)
  rintro ⟨r,lr,sr,yr⟩
  have rs := ge_touch (frame_direction.mp sr) (sym _ _ ys) (sym _ _ yr)
  exact miss (frame_direction.mpr (am_along (frame_direction.mp lr) (am_rev rs)))

theorem single_tests (sym : ∀ x y, Q x y → Q y x)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧
      ∀ x u v l m, ContactPath Q a k x u → ContactPath Q a k x v →
        (¬ ∃ j, Contact.A Q l j ∧ Contact.A Q m j ∧ Q u j ∧ Q v j) →
        ¬ ∃ i, Contact.A Q l i ∧ Contact.A Q m i ∧ Q x i)
    (same : ∀ i, Contact.A Q i x ↔ Contact.A Q i y) (xt : Q x t) (ys : Q y s)
    (ts : Contact.A Q t s) : ∀ i, Contact.A Q i t ↔ Contact.A Q i s :=
  fun _ => ⟨single_test sym resolve gap same xt ys ts,
    single_test sym resolve gap (fun i => (same i).symm) ys xt (local_incidence ts)⟩

/-- Read a shared comparison backwards through both of its tests. -/
theorem single_reverse (sym : ∀ x y, Q x y → Q y x)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o)
    (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧
      ∀ x u v l m, ContactPath Q a k x u → ContactPath Q a k x v →
        (¬ ∃ j, Contact.A Q l j ∧ Contact.A Q m j ∧ Q u j ∧ Q v j) →
        ¬ ∃ i, Contact.A Q l i ∧ Contact.A Q m i ∧ Q x i)
    (same : ∀ i, Contact.A Q i x ↔ Contact.A Q i y)
    (share : SharedContact Q e f x y) (ef : Contact.A Q e f) :
    ∀ i, Contact.A Q i e ↔ Contact.A Q i f := by
  obtain ⟨_,t,s,et,xt,ts,fs,ys⟩ := share
  exact single_tests sym resolve gap (single_tests sym resolve gap same xt ys ts) (sym _ _ et) (sym _ _ fs) ef

/-- A single specified output across disjoint live rows suffices.
    No second step or coverage on arbitrary inputs is assumed. -/
theorem single_same (sym : ∀ x y, Q x y → Q y x)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o)
    (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧
      ∀ x u v l m, ContactPath Q a k x u → ContactPath Q a k x v →
        (¬ ∃ j, Contact.A Q l j ∧ Contact.A Q m j ∧ Q u j ∧ Q v j) →
        ¬ ∃ i, Contact.A Q l i ∧ Contact.A Q m i ∧ Q x i) (xt : Q x t) (ys : Q y s)
    (xy : Contact.A Q x y) : ∀ i, Contact.A Q i x ↔ Contact.A Q i y := by
  rcases xy with row|off
  · exact fun i => ⟨fun p => frame_direction.mpr
      (am_along (frame_direction.mp p) (am_rev row)),fun p => frame_direction.mpr
      (am_along (frame_direction.mp p) row)⟩
  obtain ⟨a,ya,_⟩ := gap x y t s xt ys off
  have ax := local_incidence ((ya.1 x).mp (.inr off))
  rcases ya.2 with ⟨blank,_⟩|⟨b,c,l,r⟩
  · exact (blank s ys).elim
  have bc := single_reverse sym resolve gap ya.1 r l.1
  have endpt := single_reverse sym resolve gap bc l ax
  exact fun i => ((ya.1 i).trans (endpt i)).symm

theorem single_flat (sym : ∀ x y, Q x y → Q y x)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o)
    (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧
      ∀ x u v l m, ContactPath Q a k x u → ContactPath Q a k x v →
        (¬ ∃ j, Contact.A Q l j ∧ Contact.A Q m j ∧ Q u j ∧ Q v j) →
        ¬ ∃ i, Contact.A Q l i ∧ Contact.A Q m i ∧ Q x i) :
    ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j := by
  intro x y t s xt ys xy i
  have p := single_same sym resolve gap xt ys xy i
  exact ⟨fun a => local_incidence (p.mp (local_incidence a)),
    fun a => local_incidence (p.mpr (local_incidence a))⟩


/-- Once intersecting directions agree, resolve one actual reading.
    The negative alternative contradicts the pullback of silence. -/
theorem single_transfer (sym : ∀ x y, Q x y → Q y x)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧
      ∀ x u v l m, ContactPath Q a k x u → ContactPath Q a k x v →
        (¬ ∃ j, Contact.A Q l j ∧ Contact.A Q m j ∧ Q u j ∧ Q v j) →
        ¬ ∃ i, Contact.A Q l i ∧ Contact.A Q m i ∧ Q x i) :
    ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i := by
  intro x y t s xt ys xy
  rcases resolve t y with hit|⟨o,z,h⟩
  · exact hit
  exfalso
  apply single_pull gap (single_same sym resolve gap xt ys xy) xt ys
    (l:=t) (m:=t) (.inl am_refl) (.inl am_refl)
  rintro ⟨i,ti,_,yi⟩
  exact z i ((h i ti).mp yi)

#print axioms single_stable
#print axioms single_pull
#print axioms single_test
#print axioms single_tests
#print axioms single_reverse
#print axioms single_same
#print axioms single_flat
#print axioms single_transfer
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
