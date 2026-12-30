import BInPass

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

/-- Each step retains exactly the part added by a divisor pass. -/
def BInStack (Q : X → X → Prop) (e o : X) (F : X → X → Prop) (i : X)
    (G : X → X → Prop) : Prop :=
  ∀ R : X → (X → X → Prop) → Prop,
    (∀ a, SameRow Q a o → R a F) →
    (∀ a b H, R a H → IntrinsicSum Q a e b → R b (BInPass Q e o H)) → R i G

theorem bin_begin (io : SameRow Q i o) : BInStack Q e o F i F :=
  fun _ start _ => start i io

theorem bin_more (path : BInStack Q e o F i G) (ij : IntrinsicSum Q i e j) :
    BInStack Q e o F j (BInPass Q e o G) :=
  fun R start step => step i j G (path R start step) ij

theorem bin_supply (hi : rc_count Q e o i) : ∃ G, BInStack Q e o F i G := by
  refine rc_induct hi (fun j => ∃ G, BInStack Q e o F j G)
    (fun _ jo => ⟨F,bin_begin jo⟩) ?_
  rintro _ _ _ ⟨_,path⟩ ij
  exact ⟨_,bin_more path ij⟩

theorem bin_layer (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (path : BInStack Q e o F i G) : rc_count Q e o i ∧ BOData Q e o G := by
  refine path (fun i H => rc_count Q e o i ∧ BOData Q e o H)
    (fun _ io => ⟨rc_null io,data⟩) ?_
  exact fun _ _ _ prev ij => ⟨rc_succ prev.1 ij,bin_data w prev.2⟩

/-- Pointwise addition survives a scan stopped before its last entry. -/
theorem bin_pass_add (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F) (out : BOData Q e o G)
    (add : ∀ n a b c, rc_count Q e o n → ¬ SameRow Q n o →
      F n a → G n b → H n c → IntrinsicSum Q a b c)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
    (left : BInPass Q e o F x a) (right : BInPass Q e o G x b)
    (sum : BInPass Q e o H x c) : IntrinsicSum Q a b c := by
  obtain ⟨m,hm,mx,total⟩ := sum
  obtain ⟨u,first⟩ := bo_exists w src hx hm
  obtain ⟨v,second⟩ := bo_exists w out hx hm
  have ua := (bin_data w src).2.2 x x u a hx nx am_refl ⟨m,hm,mx,first⟩ left
  have vb := (bin_data w out).2.2 x x v b hx nx am_refl ⟨m,hm,mx,second⟩ right
  exact (ag_rows w ua vb am_refl).mp (bsp_diff_scan (F:=H) w out src
    (fun n l r t hn nn h g f' => add n t r l hn nn f' g h) total second first)

/-- At every order and endpoint the new total is the forward difference
    of the two preceding totals based at F and at its next divisor layer. -/
theorem bin_delta (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (path : BInStack Q e o F i G) :
    ∃ H, BInStack Q e o (BODiv Q e o F) i H ∧
      ∀ x a b c, BOTotal Q e o G x a → BOTotal Q e o (BInPass Q e o G) x b →
        BOTotal Q e o H x c → IntrinsicSum Q a b c := by
  have joint : BOData Q e o G ∧ ∃ H, BInStack Q e o (BODiv Q e o F) i H ∧
      ∀ n a b c, rc_count Q e o n → ¬ SameRow Q n o → G n a →
        BInPass Q e o G n b → H n c → IntrinsicSum Q a b c := by
    refine path (fun j U => BOData Q e o U ∧ ∃ V, BInStack Q e o (BODiv Q e o F) j V ∧
      ∀ n a b c, rc_count Q e o n → ¬ SameRow Q n o → U n a →
        BInPass Q e o U n b → V n c → IntrinsicSum Q a b c) ?_ ?_
    · exact fun _ jo => ⟨data,_,bin_begin jo,fun _ _ _ _ => bin_add w data⟩
    rintro _ _ _ ⟨old,_,other,add⟩ ij
    exact ⟨bin_data w old,_,bin_more other ij,fun _ _ _ _ =>
      bin_pass_add w old (bin_data w old) add⟩
  obtain ⟨g,H,hpath,rel⟩ := joint
  have a := bin_data w g
  have b := (bin_layer w (bo_repeat_data w data) hpath).2
  exact ⟨H,hpath,fun _ _ _ _ => bk_sum (F:=BOScan Q e o G o) w (bo_sum_data w a)
    (bo_sum_data w b) (fun _ _ _ _ _ _ => bk_sum (F:=G) w a b rel)⟩

#print axioms BInStack
#print axioms bin_begin
#print axioms bin_more
#print axioms bin_supply
#print axioms bin_layer
#print axioms bin_pass_add
#print axioms bin_delta
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
