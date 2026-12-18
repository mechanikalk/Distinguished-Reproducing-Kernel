import RHCutPrecision

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}
variable {A B C E F G H I J N R T U V W Y Z : X}

/-- A two-sided Dedekind cut in the recovered rationals. Roundedness
    in both directions includes downward and upward closure.
    Locatedness only tests pairs in strict order. -/
def LocatedCut (Q : X → X → Prop) (e o : X) (A B : X → Prop) : Prop :=
  (∃ x, A x) ∧ (∃ y, B y) ∧
  (∀ x, A x ↔ ZRational Q e o x ∧ ∃ y, A y ∧ ro_less Q e o x y) ∧
  (∀ y, B y ↔ ZRational Q e o y ∧ ∃ x, B x ∧ ro_less Q e o x y) ∧
  (∀ x y, A x → B y → ro_less Q e o x y) ∧
  ∀ x y, ZRational Q e o x → ZRational Q e o y → ro_less Q e o x y → A x ∨ B y

/-- Existence by the two unions of open rays. The strict successor
    bounds put the endpoints themselves in those unions. -/
theorem cut_exists (w : rw_marked Q e o f M D P) (kval : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (ck : rc_count Q e o k) (cj : rc_count Q e o j) :
    ∃ A B, LocatedCut Q e o A B ∧ ∀ n s h, CutInterval Q e o K k j n s h → A s ∧ B h := by
  let Left (x : X) := ZRational Q e o x ∧
    ∃ n s h, CutInterval Q e o K k j n s h ∧ ro_less Q e o x s
  let Right (y : X) := ZRational Q e o y ∧
    ∃ n s h, CutInterval Q e o K k j n s h ∧ ro_less Q e o h y
  have encloses : ∀ n s h, CutInterval Q e o K k j n s h → Left s ∧ Right h := by
    intro n s h one
    obtain ⟨rs,rh⟩ := cut_rat_ends w kval one
    obtain ⟨cn,_⟩ := cut_data w kval one
    obtain ⟨m,nm⟩ := (an_group w).reversible.toProbeSum.total n e
    obtain ⟨t,g,two⟩ := cut_interval w kval ck cj (rc_succ cn nm) (roc_live w cn nm)
    obtain ⟨st,gh⟩ := cut_inside w kval one two nm
    exact ⟨⟨rs,m,t,g,two,st⟩,rh,m,t,g,two,gh⟩
  obtain ⟨u,v,first⟩ := cut_interval w kval ck cj (count_one w) (am_one_live w)
  obtain ⟨lu,rv⟩ := encloses e u v first
  refine ⟨Left,Right,⟨⟨u,lu⟩,⟨v,rv⟩,?_,?_,?_,?_⟩,encloses⟩
  · intro x
    constructor
    · rintro ⟨rx,n,s,h,one,xs⟩
      exact ⟨rx,s,(encloses n s h one).1,xs⟩
    rintro ⟨rx,y,⟨_,n,s,h,one,ys⟩,xy⟩
    exact ⟨rx,n,s,h,one,ro_trans w xy ys⟩
  · intro y
    constructor
    · rintro ⟨ry,n,s,h,one,hy⟩
      exact ⟨ry,h,(encloses n s h one).2,hy⟩
    rintro ⟨ry,x,⟨_,n,s,h,one,hx⟩,xy⟩
    exact ⟨ry,n,s,h,one,ro_trans w hx xy⟩
  · rintro x y ⟨_,_,_,_,one,xs⟩ ⟨_,_,_,_,two,gy⟩
    exact ro_trans w (ro_trans w xs (cut_cross w kval ck cj one two)) gy
  intro x y rx ry xy
  obtain ⟨n,s,h,one,xs|hy⟩ := cut_locate w kval ck cj rx ry xy
  · exact .inl ⟨rx,n,s,h,one,xs⟩
  exact .inr ⟨ry,n,s,h,one,hy⟩

#print axioms LocatedCut
#print axioms cut_exists
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
