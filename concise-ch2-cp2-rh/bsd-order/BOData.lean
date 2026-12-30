import BOScan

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

/-- Existence and uniqueness of an integer response at positive inputs. -/
def BOData (Q : X → X → Prop) (e o : X) (F : X → X → Prop) : Prop :=
  (∀ x, rc_count Q e o x → ¬ SameRow Q x o → ∃ u, F x u) ∧
  (∀ x u, rc_count Q e o x → ¬ SameRow Q x o → F x u → Whole Q e o u) ∧
  ∀ x y u v, rc_count Q e o x → ¬ SameRow Q x o → SameRow Q x y →
    F x u → F y v → SameRow Q u v

/-- Only positive count inputs are observed. -/
def BOAgree (Q : X → X → Prop) (e o : X) (F G : X → X → Prop) : Prop :=
  ∀ x u v, rc_count Q e o x → ¬ SameRow Q x o → F x u → G x v → SameRow Q u v

theorem bo_whole (w : rw_marked Q e o f M D P) (hu : Whole Q e o u)
    (uv : SameRow Q u v) : Whole Q e o v := by
  rcases hu with h|⟨a,ha,au⟩
  · exact .inl (count_move w h uv)
  exact .inr ⟨a,ha,(ag_rows w am_refl uv am_refl).mp au⟩

theorem bo_input (w : rw_marked Q e o f M D P) (src : BXCoefficients Q e o c n q) :
    BOData Q e o (BXProduct Q e o c) := by
  refine ⟨src.2.2.1,?_,?_⟩
  · intro x u _ _ h
    obtain ⟨a,ha,_,eq|neg⟩ := (src.2.2.2.1 x u h).2.2.1
    · exact .inl (count_move w ha (am_rev eq))
    exact .inr ⟨a,ha,neg⟩
  intro x y u v _ _ xy left right
  exact ((src.2.2.2.1 x u left).2.2.2.2 y v xy).mp right

theorem bo_exists (w : rw_marked Q e o f M D P) (src : BOData Q e o F)
    (hd : rc_count Q e o d) (hn : rc_count Q e o n) :
    ∃ s, BOScan Q e o F d n s := by
  refine rc_induct hn (fun x => ∃ s, BOScan Q e o F d x s)
    (fun _ xo => ⟨o,bo_start xo am_refl⟩) ?_
  rintro a b ha ⟨u,old⟩ ab
  rcases cd_decide w (rc_succ ha ab) hd with hit|miss
  · obtain ⟨t,read⟩ := src.1 b (rc_succ ha ab) (roc_live w ha ab)
    obtain ⟨v,uv⟩ := (an_group w).reversible.toProbeSum.total u t
    exact ⟨v,bo_next ha old ab (.inl ⟨hit,t,read,uv⟩)⟩
  exact ⟨u,bo_next ha old ab (.inr ⟨miss,am_refl⟩)⟩

theorem bo_signed (w : rw_marked Q e o f M D P) (src : BOData Q e o F)
    (read : BOScan Q e o F d n s) : Whole Q e o s := by
  refine read (fun _ u => Whole Q e o u) (fun _ _ _ uo => .inl (rc_null uo)) ?_
  rintro a b u v ha ih ab (⟨_,t,hit,add⟩|⟨_,uv⟩)
  · exact whole_add w ih (src.2.1 b t (rc_succ ha ab) (roc_live w ha ab) hit) add
  exact bo_whole w ih uv

#print axioms BOData
#print axioms BOAgree
#print axioms bo_whole
#print axioms bo_input
#print axioms bo_exists
#print axioms bo_signed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
