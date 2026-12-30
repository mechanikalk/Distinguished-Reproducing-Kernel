import RHCutBound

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

/-- Use the previous diagonal recursion with relations as values.
    Addition is intrinsic, so no function choosing representatives
    or external summation operator occurs in this definition. -/
def CutSum (Q : X → X → Prop) (e o : X) (K : X → X → X → Prop) (k j n s : X) : Prop :=
  ∃ V : X → Prop, AxisSection Q e o K (fun u => SameRow Q u o)
    (fun A B y => ∃ a b, A a ∧ B b ∧ IntrinsicSum Q a b y)
    (fun c T => T = CutWeight Q e o K k j c) n V ∧ V s

theorem cut_next (prev : CutSum Q e o K k j x a) (xy : IntrinsicSum Q x e y)
    (read : K y y c) (term : CutWeight Q e o K k j c b)
    (add : IntrinsicSum Q a b s) : CutSum Q e o K k j y s := by
  obtain ⟨A,run,ha⟩ := prev
  exact ⟨fun z => ∃ u v, A u ∧ CutWeight Q e o K k j c v ∧ IntrinsicSum Q u v z,
    fun _ init step => step x y c A _ (run _ init step) xy read rfl,a,b,ha,term,add⟩

theorem cut_induct (sum : CutSum Q e o K k j n s) (R : X → X → Prop)
    (start : ∀ x y, SameRow Q x o → SameRow Q y o → R x y)
    (step : ∀ x y a b c t, rc_count Q e o x → CutSum Q e o K k j x a → R x a →
      IntrinsicSum Q x e y → K y y c → CutWeight Q e o K k j c b →
      IntrinsicSum Q a b t → R y t) : R n s := by
  obtain ⟨V,run,vs⟩ := sum
  let sectionAt := AxisSection Q e o K (fun u => SameRow Q u o)
    (fun A B y => ∃ a b, A a ∧ B b ∧ IntrinsicSum Q a b y)
    (fun c T => T = CutWeight Q e o K k j c)
  have data : sectionAt n V ∧ rc_count Q e o n ∧ ∀ t, V t → R n t := by
    refine run (fun x U => sectionAt x U ∧ rc_count Q e o x ∧ ∀ t, U t → R x t) ?_ ?_
    · intro x xo
      exact ⟨fun _ init _ => init x xo,rc_null xo,fun t => start x t xo⟩
    rintro x y c U W ⟨prev,cx,ih⟩ xy read rfl
    refine ⟨fun _ init next => next x y c U _ (prev _ init next) xy read rfl,rc_succ cx xy,?_⟩
    rintro t ⟨a,b,ua,term,add⟩
    exact step x y a b c t cx ⟨U,prev,ua⟩ (ih a ua) xy read term add
  exact data.2.2 s vs

theorem cut_cases (sum : CutSum Q e o K k j n s) :
    (SameRow Q n o ∧ SameRow Q s o) ∨
    ∃ x a b c, rc_count Q e o x ∧ CutSum Q e o K k j x a ∧ IntrinsicSum Q x e n ∧
      K n n c ∧ CutWeight Q e o K k j c b ∧ IntrinsicSum Q a b s := by
  exact cut_induct sum (fun n s => (SameRow Q n o ∧ SameRow Q s o) ∨
    ∃ x a b c, rc_count Q e o x ∧ CutSum Q e o K k j x a ∧ IntrinsicSum Q x e n ∧
      K n n c ∧ CutWeight Q e o K k j c b ∧ IntrinsicSum Q a b s)
    (fun _ _ xo yo => .inl ⟨xo,yo⟩)
    (fun _ _ _ _ _ _ cx prev _ xy read term add => .inr ⟨_,_,_,_,cx,prev,xy,read,term,add⟩)

theorem cut_total (w : rw_marked Q e o f M D P) (kval : ∀ x y z, K x y z ↔ ac_compact Q e o x y z) (ck : rc_count Q e o k) (cj : rc_count Q e o j) (cn : rc_count Q e o n) :
    ∃ s, CutSum Q e o K k j n s := by
  refine rc_induct cn (fun x => ∃ a, CutSum Q e o K k j x a) ?_ ?_
  · intro x xo
    exact ⟨o,fun y => SameRow Q y o,fun _ init _ => init x xo,am_refl⟩
  rintro x y cx ⟨a,prev⟩ xy
  obtain ⟨c,cc,_⟩ := (ac_total w y y).1
  have read := (kval y y c).mpr cc
  obtain ⟨b,term⟩ := cut_term w ck cj (ro_rise w (roc_nonnegative w cx) (ro_unit w) xy) read
  obtain ⟨s,add⟩ := (an_group w).reversible.toProbeSum.total a b
  exact ⟨s,cut_next prev xy read term add⟩

#print axioms CutSum
#print axioms cut_next
#print axioms cut_induct
#print axioms cut_cases
#print axioms cut_total
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
