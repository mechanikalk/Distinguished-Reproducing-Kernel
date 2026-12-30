import RHReportJoint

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


/-- Transport a positive test between points already known to have
    identical directions. The only two path outputs used are at
    the seed itself and its endpoint. -/
theorem reach_up (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧
      ∀ x z i u v, Q x i → Q z i → ContactPath Q a k x u → ContactPath Q a k z v →
        ∃ j, (∀ l, Contact.A Q l i → Contact.A Q l j) ∧ Q u j ∧ Q v j)
    (same : ∀ i, Contact.A Q i x ↔ Contact.A Q i y) (xt : Q x t) (ys : Q y s) :
    ∃ r, (∀ i, Contact.A Q i t → Contact.A Q i r) ∧ Q y r := by
  rcases (same x).mp (.inl am_refl) with row|off
  · exact ⟨t,fun _ a => a,(row t).mpr xt⟩
  obtain ⟨a,xa,keep⟩ := gap y x s t ys xt (fun ⟨j,yj,xj⟩ => off ⟨j,xj,yj⟩)
  have dir (i : X) := (xa.1 i).symm.trans (same i)
  have ay : ContactPath Q a y a y := by
    rcases xa.2 with ⟨zero,_⟩|⟨z,b,⟨_,u,v,au,_,uv,yv,_⟩,_⟩
    · exact (zero t xt).elim
    have one : SharedContact Q a y a y :=
      ⟨(dir a).mp (.inl am_refl),u,v,au,au,uv,yv,yv⟩
    exact ⟨dir,.inr ⟨a,y,one,one⟩⟩
  obtain ⟨j,tj,aj,_⟩ := keep x x t a a xt xt xa xa
  obtain ⟨r,jr,yr,_⟩ := keep a a j y y aj aj ay ay
  exact ⟨r,fun i it => jr i (tj i it),yr⟩

/-- The return in the other order makes inclusion exact. Both
    tests at the original point agree because they meet there. -/
theorem reach_back (sym : ∀ x y, Q x y → Q y x)
    (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧
      ∀ x z i u v, Q x i → Q z i → ContactPath Q a k x u → ContactPath Q a k z v →
        ∃ j, (∀ l, Contact.A Q l i → Contact.A Q l j) ∧ Q u j ∧ Q v j)
    (same : ∀ i, Contact.A Q i x ↔ Contact.A Q i y) (xt : Q x t) (ys : Q y s) :
    ∃ r, (∀ i, Contact.A Q i t ↔ Contact.A Q i r) ∧ Q y r := by
  obtain ⟨r,tr,yr⟩ := reach_up gap same xt ys
  obtain ⟨v,rv,xv⟩ := reach_up gap (fun i => (same i).symm) yr xt
  have tv := ge_touch (frame_direction.mp (rv t (tr t (.inl am_refl))))
    (sym _ _ xt) (sym _ _ xv)
  exact ⟨r,fun i => ⟨tr i,fun ir =>
    frame_direction.mpr (am_along (frame_direction.mp (rv i ir)) (am_rev tv))⟩,yr⟩

theorem reach_tests (sym : ∀ x y, Q x y → Q y x)
    (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧
      ∀ x z i u v, Q x i → Q z i → ContactPath Q a k x u → ContactPath Q a k z v →
        ∃ j, (∀ l, Contact.A Q l i → Contact.A Q l j) ∧ Q u j ∧ Q v j)
    (same : ∀ i, Contact.A Q i x ↔ Contact.A Q i y) (xt : Q x t) (ys : Q y s)
    (ts : Contact.A Q t s) : ∀ i, Contact.A Q i t ↔ Contact.A Q i s := by
  obtain ⟨r,tr,yr⟩ := reach_back sym gap same xt ys
  have rs := ge_touch (frame_direction.mp ((tr s).mp (local_incidence ts)))
    (sym _ _ ys) (sym _ _ yr)
  intro i
  exact (tr i).trans ⟨fun ir => frame_direction.mpr
    (am_along (frame_direction.mp ir) (am_rev rs)),fun is' => frame_direction.mpr
    (am_along (frame_direction.mp is') rs)⟩

/-- Read a shared comparison backwards through both of its tests. -/
theorem reach_reverse (sym : ∀ x y, Q x y → Q y x)
    (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧
      ∀ x z i u v, Q x i → Q z i → ContactPath Q a k x u → ContactPath Q a k z v →
        ∃ j, (∀ l, Contact.A Q l i → Contact.A Q l j) ∧ Q u j ∧ Q v j)
    (same : ∀ i, Contact.A Q i x ↔ Contact.A Q i y)
    (share : SharedContact Q e f x y) (ef : Contact.A Q e f) :
    ∀ i, Contact.A Q i e ↔ Contact.A Q i f := by
  obtain ⟨_,t,s,et,xt,ts,fs,ys⟩ := share
  exact reach_tests sym gap (reach_tests sym gap same xt ys ts) (sym _ _ et) (sym _ _ fs) ef

/-- A single specified output across disjoint live rows suffices.
    No second step or coverage on arbitrary inputs is assumed. -/
theorem reach_same (sym : ∀ x y, Q x y → Q y x)
    (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧
      ∀ x z i u v, Q x i → Q z i → ContactPath Q a k x u → ContactPath Q a k z v →
        ∃ j, (∀ l, Contact.A Q l i → Contact.A Q l j) ∧ Q u j ∧ Q v j) (xt : Q x t) (ys : Q y s)
    (xy : Contact.A Q x y) : ∀ i, Contact.A Q i x ↔ Contact.A Q i y := by
  rcases xy with row|off
  · exact fun i => ⟨fun p => frame_direction.mpr
      (am_along (frame_direction.mp p) (am_rev row)),fun p => frame_direction.mpr
      (am_along (frame_direction.mp p) row)⟩
  obtain ⟨a,ya,_⟩ := gap x y t s xt ys off
  have ax := local_incidence ((ya.1 x).mp (.inr off))
  rcases ya.2 with ⟨blank,_⟩|⟨b,c,l,r⟩
  · exact (blank s ys).elim
  have bc := reach_reverse sym gap ya.1 r l.1
  have endpt := reach_reverse sym gap bc l ax
  exact fun i => ((ya.1 i).trans (endpt i)).symm

theorem reach_flat (sym : ∀ x y, Q x y → Q y x)
    (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧
      ∀ x z i u v, Q x i → Q z i → ContactPath Q a k x u → ContactPath Q a k z v →
        ∃ j, (∀ l, Contact.A Q l i → Contact.A Q l j) ∧ Q u j ∧ Q v j) :
    ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j := by
  intro x y t s xt ys xy i
  have p := reach_same sym gap xt ys xy i
  exact ⟨fun a => local_incidence (p.mp (local_incidence a)),
    fun a => local_incidence (p.mpr (local_incidence a))⟩

theorem reach_transfer (sym : ∀ x y, Q x y → Q y x)
    (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧
      ∀ x z i u v, Q x i → Q z i → ContactPath Q a k x u → ContactPath Q a k z v →
        ∃ j, (∀ l, Contact.A Q l i → Contact.A Q l j) ∧ Q u j ∧ Q v j) :
    ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i := by
  intro x y t s xt ys xy
  obtain ⟨r,tr,yr⟩ := reach_up gap (reach_same sym gap xt ys xy) xt ys
  exact ⟨r,tr t (.inl am_refl),yr⟩

#print axioms reach_up
#print axioms reach_back
#print axioms reach_tests
#print axioms reach_reverse
#print axioms reach_same
#print axioms reach_flat
#print axioms reach_transfer
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
