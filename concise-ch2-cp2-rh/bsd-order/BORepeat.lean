import BOBack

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X}

/-- Start with the supplied observation. Each unit step reads its
    predecessor at every divisor of the new input. -/
def BORepeat (Q : X → X → Prop) (e o : X) (F : X → X → Prop)
    (n : X) (G : X → X → Prop) : Prop :=
  ∀ C : X → (X → X → Prop) → Prop,
    (∀ a, SameRow Q a o → C a F) →
    (∀ a b H, C a H → IntrinsicSum Q a e b → C b (BODiv Q e o H)) → C n G

theorem bo_begin (no : SameRow Q n o) : BORepeat Q e o F n F :=
  fun _ start _ => start n no

theorem bo_more (path : BORepeat Q e o F a G) (ab : IntrinsicSum Q a e b) :
    BORepeat Q e o F b (BODiv Q e o G) :=
  fun C start step => step a b G (path C start step) ab

theorem bo_supply (hn : rc_count Q e o n) : ∃ G, BORepeat Q e o F n G := by
  refine rc_induct hn (fun x => ∃ H, BORepeat Q e o F x H)
    (fun _ xo => ⟨F,bo_begin xo⟩) ?_
  rintro a b _ ⟨H,h⟩ ab
  exact ⟨_,bo_more h ab⟩

theorem bo_layer (w : rw_marked Q e o f M D P) (src : BOData Q e o F)
    (path : BORepeat Q e o F n G) : rc_count Q e o n ∧ BOData Q e o G := by
  refine path (fun x H => rc_count Q e o x ∧ BOData Q e o H)
    (fun _ xo => ⟨rc_null xo,src⟩) ?_
  exact fun _ _ _ old ab => ⟨rc_succ old.1 ab,bo_repeat_data w old.2⟩

theorem bo_last (path : BORepeat Q e o F n G) (C : X → (X → X → Prop) → Prop)
    (start : ∀ a, SameRow Q a o → C a F)
    (step : ∀ a b H, BORepeat Q e o F a H → IntrinsicSum Q a e b → C b (BODiv Q e o H)) :
    C n G := by
  refine (path (fun x H => BORepeat Q e o F x H ∧ C x H)
    (fun _ xo => ⟨bo_begin xo,start _ xo⟩) ?_).2
  exact fun a b H old ab => ⟨bo_more old.1 ab,step a b H old.1 ab⟩

/-- Comparison works in both directions at every common depth.
    No decomposition into prime powers is used to invert the scans. -/
theorem bo_layers (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F) (out : BOData Q e o H)
    (left : BORepeat Q e o F n G) (right : BORepeat Q e o H m I)
    (nm : SameRow Q n m) :
    BOAgree Q e o G I ↔ BOAgree Q e o F H := by
  refine (left (fun x R => (rc_count Q e o x ∧ BOData Q e o R) ∧
    ∀ y S, BORepeat Q e o H y S → SameRow Q x y →
      (BOAgree Q e o R S ↔ BOAgree Q e o F H)) ?_ ?_).2 m I right nm
  · intro x xo
    refine ⟨⟨rc_null xo,src⟩,?_⟩
    intro y S r
    refine bo_last r (fun b T => SameRow Q x b → (BOAgree Q e o F T ↔ BOAgree Q e o F H))
      (fun _ _ _ => Iff.rfl) ?_
    intro i j T path ij xj
    exact (roc_live w (bo_layer w out path).1 ij (am_trans (am_rev xj) xo)).elim
  rintro a b R ⟨⟨ha,hR⟩,ih⟩ ab
  refine ⟨⟨rc_succ ha ab,bo_repeat_data w hR⟩,?_⟩
  intro y S r
  refine bo_last r (fun z T => SameRow Q b z →
    (BOAgree Q e o (BODiv Q e o R) T ↔ BOAgree Q e o F H))
    (fun _ zo bz => (roc_live w ha ab (am_trans bz zo)).elim) ?_
  intro i j T path ij bj
  exact (bo_div_iff w hR (bo_layer w out path).2).trans
    (ih i T path (rc_injective w ab ij bj))

#print axioms BORepeat
#print axioms bo_begin
#print axioms bo_more
#print axioms bo_supply
#print axioms bo_layer
#print axioms bo_last
#print axioms bo_layers
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
