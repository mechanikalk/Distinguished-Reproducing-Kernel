import RHCutValue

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

variable {U₁ U₂ V₁ V₂ W₁ W₂ : X → Prop} {k' j' : X}

/-- Any cut containing the endpoints has exactly the indicated
    lower and upper predicates. This proves uniqueness pointwise. -/
theorem cut_identify (w : rw_marked Q e o f M D P) (kval : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (ck : rc_count Q e o k) (cj : rc_count Q e o j)
    (cut : LocatedCut Q e o U₁ U₂) (bounds : ∀ n s h, CutInterval Q e o K k j n s h → U₁ s ∧ U₂ h) :
    (∀ x, U₁ x ↔ ZRational Q e o x ∧ ∃ n s h, CutInterval Q e o K k j n s h ∧ ro_less Q e o x s) ∧
    (∀ y, U₂ y ↔ ZRational Q e o y ∧ ∃ n s h, CutInterval Q e o K k j n s h ∧ ro_less Q e o h y) := by
  obtain ⟨_,_,left,right,sep,_⟩ := cut
  constructor
  · intro x
    constructor
    · intro hx
      obtain ⟨rx,y,hy,xy⟩ := (left x).mp hx
      obtain ⟨n,s,h,one,xs|hy'⟩ := cut_locate w kval ck cj rx ((left y).mp hy).1 xy
      · exact ⟨rx,n,s,h,one,xs⟩
      exact False.elim (ro_reverse w hy' (sep _ _ hy (bounds n s h one).2))
    rintro ⟨rx,n,s,h,one,xs⟩
    exact (left x).mpr ⟨rx,s,(bounds n s h one).1,xs⟩
  intro y
  constructor
  · intro hy
    obtain ⟨ry,x,hx,xy⟩ := (right y).mp hy
    obtain ⟨n,s,h,one,xs|hy'⟩ := cut_locate w kval ck cj ((right x).mp hx).1 ry xy
    · exact False.elim (ro_reverse w xs (sep _ _ (bounds n s h one).1 hx))
    exact ⟨ry,n,s,h,one,hy'⟩
  rintro ⟨ry,n,s,h,one,hy⟩
  exact (right y).mpr ⟨ry,h,(bounds n s h one).2,hy⟩

theorem cut_unique_value (w : rw_marked Q e o f M D P) (kval : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (ck : rc_count Q e o k) (cj : rc_count Q e o j)
    (cut : LocatedCut Q e o U₁ U₂) (bounds : ∀ n s h, CutInterval Q e o K k j n s h → U₁ s ∧ U₂ h)
    (other : LocatedCut Q e o V₁ V₂)
    (same : ∀ n s h, CutInterval Q e o K k j n s h → V₁ s ∧ V₂ h) :
    (∀ x, U₁ x ↔ V₁ x) ∧ ∀ x, U₂ x ↔ V₂ x := by
  obtain ⟨left,right⟩ := cut_identify w kval ck cj cut bounds
  obtain ⟨left',right'⟩ := cut_identify w kval ck cj other same
  exact ⟨fun x => (left x).trans (left' x).symm,fun x => (right x).trans (right' x).symm⟩

#print axioms cut_identify
#print axioms cut_unique_value
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
