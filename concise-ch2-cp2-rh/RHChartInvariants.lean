import RHChartWord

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

variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool} {A B C E F G U V W Z : X × X}
variable {R S : (X × X) → (X × X) → Prop} {T : X → X → Prop}

/-- No simultaneous choice of image representatives is needed. -/
theorem chart_cross (w : rw_marked Q e o f M D P)
    (law : hs_preserves Q e o sign R)
    (one : ChartPart Q e o R a x) (two : ChartPart Q e o R b y)
    (three : ChartPart Q e o R c u) (four : ChartPart Q e o R d v) :
    GramCross Q e o sign (e,a) (e,b) (e,c) (e,d) r ↔
    GramCross Q e o sign (e,x) (e,y) (e,u) (e,v) r := by
  obtain ⟨_,ni,A,ha,sa⟩ := one
  obtain ⟨_,nj,B,hb,sb⟩ := two
  obtain ⟨_,nk,C,hc,sc⟩ := three
  obtain ⟨_,nl,E,hd,sd⟩ := four
  refine Iff.trans ?_ (gram_scale (sign:=sign) w am_unit am_unit am_unit am_unit
    ni nj nk nl sa sb sc sd).symm
  constructor
  · rintro ⟨i,j,k,l,p,q,s,t,h⟩
    exact ⟨i,j,k,l,(law ha hc _).mp p,(law hb hd _).mp q,(law ha hd _).mp s,(law hb hc _).mp t,h⟩
  rintro ⟨i,j,k,l,p,q,s,t,h⟩
  exact ⟨i,j,k,l,(law ha hc _).mpr p,(law hb hd _).mpr q,(law ha hd _).mpr s,(law hb hc _).mpr t,h⟩

variable {ι : Type} {α : ι} {Y Z' : ι → X}
variable {H : (ι → ι → X → Prop) → X → Prop}

/-- At the recovered weight, closed products of normalized entries of
    the returned tables agree, including the zero compact products. -/
theorem chart_kernel_word (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (path : EdgeWord Q e o α α H) (move : ∀ j, ChartPart Q e o R (Y j) (Z' j)) :
    (hs_preserves Q e o true R →
      (H (fun i j => Amplitude Q e o K (Y i) (Y j)) x ↔
       H (fun i j => Amplitude Q e o K (Z' i) (Z' j)) x)) ∧
    (hs_preserves Q e o false R → (∀ j, rball Q e o (Y j)) →
      (H (fun i j => Amplitude Q e o L (Y i) (Y j)) x ↔
       H (fun i j => Amplitude Q e o L (Z' i) (Z' j)) x)) := by
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨a,two⟩ := add e e
  obtain ⟨b,three⟩ := add a e
  have count := rc_succ (rc_succ (count_one w) two) three
  constructor
  · intro law
    have eq (i j z : X) : Amplitude Q e o K i j z ↔
        Amplitude Q e o (WeightAt Q e o (fun m n => hs_pair Q e o true e m e n) b) i j z :=
      cubic_amplitudes (U:=fun _ => True) (fun _ _ _ _ _ => compact_base_weight w k' two three)
        True.intro True.intro
    exact (automorphy_word path (fun i j => eq (Y i) (Y j))).trans
      ((chart_plus_word w pin law path move count).trans
        (automorphy_word path (fun i j => eq (Z' i) (Z' j))).symm)
  intro law ball
  have target (i : ι) : rball Q e o (Z' i) := by
    obtain ⟨_,hi⟩ := move i
    exact (ball_lift_iff w law hi).mp (ball i)
  have eq {i j : X} (bi : rball Q e o i) (bj : rball Q e o j) (z : X) :
      Amplitude Q e o L i j z ↔ Amplitude Q e o (WeightAt Q e o (InverseEntry Q e o) b) i j z :=
    cubic_amplitudes (fun _ _ p q _ => partner_inverse_weight w l' two three p q) bi bj
  exact (automorphy_word path (fun i j => eq (ball i) (ball j))).trans
    ((chart_minus_word w pin law path move ball count).trans
      (automorphy_word path (fun i j => eq (target i) (target j))).symm)

#print axioms chart_cross
#print axioms chart_kernel_word
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
