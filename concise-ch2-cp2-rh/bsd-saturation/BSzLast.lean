import BSzStop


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
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- Only proper divisors of n are consulted. Equal values there permit
    the same scan, including exactly the same intermediate totals. -/
theorem bsz_copy (w : rw_marked Q e o f M D P) (out : BOData Q e o G)
    (agree : ∀ d x y, rc_count Q e o d → ¬ SameRow Q d o → CountDvd Q e o d n →
      Smaller Q e o d n → F d x → G d y → SameRow Q x y)
    (hit : BInPass Q e o F n v) : BInPass Q e o G n v := by
  obtain ⟨a,ha,an',scan⟩ := hit
  refine ⟨a,ha,an',scan (fun b x => Smaller Q e o b n → BOScan Q e o G n b x)
    (fun _ _ bo xo _ => bo_start bo xo) ?_ ⟨e,count_one w,am_one_live w,an'⟩⟩
  intro b c x y hb ih bc step lt
  refine bo_next hb (ih (read_smaller_back w bc lt)) bc ?_
  rcases step with ⟨dvd,s,cs,xs⟩|miss
  · have hc := rc_succ hb bc
    have nc := roc_live w hb bc
    obtain ⟨u,cu⟩ := out.1 c hc nc
    exact .inl ⟨dvd,u,cu,(ag_rows w am_refl (agree c s u hc nc dvd lt cs cu) am_refl).mp xs⟩
  exact .inr miss

theorem bsz_blank (w : rw_marked Q e o f M D P)
    (zero : ∀ d x, rc_count Q e o d → ¬ SameRow Q d o → CountDvd Q e o d n →
      Smaller Q e o d n → F d x → SameRow Q x o)
    (hit : BInPass Q e o F n v) : SameRow Q v o := by
  obtain ⟨a,_,an',scan⟩ := hit
  refine scan (fun b x => Smaller Q e o b n → SameRow Q x o)
    (fun _ _ _ xo _ => xo) ?_ ⟨e,count_one w,am_one_live w,an'⟩
  intro b c x y hb ih bc step lt
  have xo := ih (read_smaller_back w bc lt)
  rcases step with ⟨dvd,s,cs,xs⟩|⟨_,xy⟩
  · have so := zero c s (rc_succ hb bc) (roc_live w hb bc) dvd lt cs
    exact am_trans (am_rev ((rc_add_zero w so).mp xs)) xo
  exact am_trans (am_rev xy) xo

/-- A single test on counts suffices for the signed row. If no longer
    chain remains, the present value is exactly the unsigned multiplicity
    and every later proper sum at that index is zero. -/
theorem bsz_last (w : rw_marked Q e o f M D P) (src : BOData Q e o F)
    (unit : F e e) (path : BInStack Q e o F s G) :
    ∃ W, BInStack Q e o (BAOnes Q e) s W ∧
      ∀ n y, rc_count Q e o n → ¬ SameRow Q n o → BSzStop Q e o W n →
        W n y → BInLast Q e o G n y := by
  refine path (fun i H => ∃ W, BInStack Q e o (BAOnes Q e) i W ∧
    ∀ n y, rc_count Q e o n → ¬ SameRow Q n o → BSzStop Q e o W n →
      W n y → BInLast Q e o H n y) ?_ ?_
  · intro i io
    refine ⟨_,bin_begin io,?_⟩
    intro n y hn nn stop ye
    have ne := bsz_first w hn nn stop
    refine ⟨fun x nx => am_trans (src.2.2 n e x e hn nn ne nx unit) (am_rev ye),?_⟩
    intro j H later v hit
    have initial : BInPass Q e o H e o := ⟨o,rc_null am_refl,
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1,bo_start am_refl am_refl⟩
    exact (bin_data w (bin_layer w src later).2).2.2 n e v o hn nn ne hit initial
  rintro i j H ⟨W,stack,ih⟩ ij
  have data := (bin_layer w (ba_ones w) stack).2
  refine ⟨_,bin_more stack ij,?_⟩
  intro n y hn nn stop ny
  have lower := fun {d : X} => bsz_down (d:=d) w data (bsz_pos w stack) hn nn stop
  constructor
  · intro v nv
    refine (bin_data w data).2.2 n n v y hn nn am_refl ?_ ny
    refine bsz_copy w data ?_ nv
    intro d x z hd nd dvd lt dx dz
    exact (ih d z hd nd (lower hd nd dvd lt) dz).1 x dx
  intro k U later v hit
  refine bsz_blank w ?_ hit
  intro d x hd nd dvd lt dx
  obtain ⟨z,dz⟩ := data.1 d hd nd
  exact (bin_later w (ih d z hd nd (lower hd nd dvd lt) dz) later).2.1 x dx

#print axioms bsz_copy
#print axioms bsz_blank
#print axioms bsz_last
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
