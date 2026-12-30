import BHsAverage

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

/-- All three comparisons use the very same prefix, numerator,
    denominator and remaining depth. The two clearings for the
    signed sums can be chosen independently after the cutoff. -/
def BHsPrefix (Q : X → X → Prop) (e o : X) (G : X → X → Prop) (j m N : X) : Prop :=
  ∀ l h u v k, BIvHarmonic Q e o N l h →
    rpow_at Q e o l j u → rpow_at Q e o h j v → am_mul Q e o u m k →
    ∀ n, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o n N →
      (∀ x, BOTotal Q e o G n x → BEBox Q e o k v n x) ∧
      BHsArea Q e o G k v n ∧ BHsAverage Q e o G k v n

theorem bhs_prefix (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hj : rc_count Q e o j) (nj : ¬ SameRow Q j o) (fade : BOFades Q e o G j)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) :
    ∃ b, rc_count Q e o b ∧ ∀ N, rc_count Q e o N → Within Q e o b N →
      BHsPrefix Q e o G j m N := by
  have all := biv_earlier w data hj nj fade
  obtain ⟨a,ha,tot⟩ := biv_original w data all m hm nm
  obtain ⟨c,hc,area⟩ := bhs_area w data all hm nm
  obtain ⟨d,hd,avg⟩ := bhs_average w data all hm nm
  obtain ⟨s,hs,cd⟩ := bb_middle_after w hc hd
  obtain ⟨b,hb,both⟩ := bb_middle_after w ha hs
  refine ⟨b,hb,?_⟩
  intro N hN bN l h u v k full lu hv um n hn nz nN
  obtain ⟨aN,sN,_⟩ := both N bN
  obtain ⟨cN,dN,_⟩ := cd N sN
  exact ⟨fun x => tot N l h u v k hN aN full lu hv um n x hn nz nN,
    area N l h u v k hN cN full lu hv um n hn nz nN,
    avg N l h u v k hN dN full lu hv um n hn nz nN⟩

theorem bhs_move (w : rw_marked Q e o f M D P) (ij : SameRow Q i j)
    (test : BHsPrefix Q e o G j m N) : BHsPrefix Q e o G i m N :=
  fun l h u v k full lu hv => test l h u v k full
    (rpow_move w lu am_refl ij am_refl) (rpow_move w hv am_refl ij am_refl)

#print axioms BHsPrefix
#print axioms bhs_prefix
#print axioms bhs_move
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
