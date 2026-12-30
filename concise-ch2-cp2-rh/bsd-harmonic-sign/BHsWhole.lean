import BCeReturn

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

/-- If d clears x to b, then b² = d (d a). Every prime dividing d
    therefore divides b. Cancel that prime and descend on d. -/
theorem bhs_whole (w : rw_marked Q e o f M D P) (hx : ZRational Q e o x)
    (ha : Whole Q e o a) (xx : am_mul Q e o x x a) : Whole Q e o x := by
  obtain ⟨d,b,hd,nd,hb,dx⟩ := hx
  refine row_count_descent w (fun d => ∀ b, ¬ SameRow Q d o →
    Whole Q e o b → am_mul Q e o d x b → Whole Q e o x) ?_ hd b nd hb dx
  intro d hd ih b nd hb dx
  rcases hs_row_cases w d e with de|ne
  · exact bo_whole w hb (am_congr w dx am_one_left de am_refl)
  obtain ⟨p,hp,c,hc,pc⟩ := count_prime_factor w hd nd ne
  obtain ⟨v,da,_⟩ := am_total w (cd_axis w hd) a
  obtain ⟨u,dv,_⟩ := am_total w (cd_axis w hd) v
  have bb := am_compose w dx (packet_commute w dx xx da) dv
  have pd : BPEven Q e o p d := ⟨c,.inl hc,pc⟩
  have pu := bp_even_times w pd (whole_mul w (.inl hd) ha da) dv
  have pb : BPEven Q e o p b := (bp_even_product w hp hb hb bb pu).elim id id
  obtain ⟨r,hr,pr⟩ := pb
  obtain ⟨s,cx,_⟩ := am_total w (cd_axis w hc) x
  have sr := (am_cancel w hp.2.1 (bhc_assoc w pc cx dx) pr).mpr am_refl
  have drop := cd_drop w hc hp.1 nd (aq_comm w pc (cd_axis w hc)) hp.2.2.1
  exact ih c hc drop r (fun co => nd ((am_zero w pc).mpr (.inr co))) hr
    (am_move w cx am_refl am_refl sr)

#print axioms bhs_whole
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
