import BYaReturn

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
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- Moving a stride through the old exclusion leaves the same prime
    column. Adding that prime then gives the enlarged exclusion. -/
theorem byb_align_filter (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hp : CountPrime Q e o p) (pt : ¬ CountDvd Q e o p t)
    (prod : am_mul Q e o p t s) (ha : Whole Q e o a)
    (rel : BEFilter Q e o p a F (BSpCut Q e o p F)) :
    BEFilter Q e o p a (BSpRough Q e o t F) (BSpRough Q e o s F) := by
  have test : BFsTest Q e o (BSpAvoid Q e o t) :=
    ⟨fun _ hi _ => bsp_avoid_cases w ht nt hi,fun _ _ _ _ ij => bsp_avoid_move w ij⟩
  have stable : BFsStable Q e o p (BSpAvoid Q e o t) :=
    fun _ _ hi _ pi' => (bsp_avoid_mul w hp hi pi' pt).symm
  have step : ∀ i u, BKStride Q e o (BSpRough Q e o t F) p i u →
      BKStride Q e o (BFsKeep Q o (BSpAvoid Q e o t) F) p i u := by
    rintro i u (⟨m,hm,pm,mu⟩|miss)
    · exact .inl ⟨m,hm,pm,mu.elim Or.inr Or.inl⟩
    exact .inr miss
  intro n x y z v hn nn nx first second nv
  refine bfs_filter w hp ha test stable rel n x y z v hn nn
    (nx.elim Or.inr Or.inl) (step n y first) ?_ ?_
  · rcases second with ⟨m,hm,pm,mz⟩|miss
    · exact .inl ⟨m,hm,pm,step m z mz⟩
    exact .inr miss
  have split := bsp_avoid_more w hp ht prod n
  rcases nv with ⟨miss,vo⟩|⟨keep,read⟩
  · rcases bsp_avoid_cases w ht nt hn with old|bad
    · have pn := (cd_decide w hp.1 hn).resolve_right (fun no => miss (split.mpr ⟨old,no⟩))
      exact .inl ⟨old,.inl ⟨pn,vo⟩⟩
    exact .inr ⟨bad,vo⟩
  obtain ⟨old,no⟩ := split.mp keep
  exact .inl ⟨old,.inr ⟨no,read⟩⟩

/-- If the successor of the endpoint is exactly d times the successor
    of i, all d copies of the total at i have full weight. -/
theorem byb_align_stride (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (hi : rc_count Q e o i) (ij : IntrinsicSum Q i e j)
    (nr : IntrinsicSum Q n e r) (dj : am_mul Q e o d j r)
    (orig : BOTotal Q e o F i u) (hit : BKAt Q e o F n d v) : am_mul Q e o d u v := by
  obtain ⟨a,ha,ae⟩ := (rc_cases hd).resolve_left nd
  obtain ⟨b,_,di⟩ := cd_mul w hd hi
  obtain ⟨c,ba⟩ := (an_group w).reversible.toProbeSum.total b a
  have bd := ag_distrib w ij di (am_one_right w (cd_axis w hd)) dj
  have cn := rc_injective w (defect_assoc w ba ae bd) nr am_refl
  exact bsl_endpoint w data hd nd hi ha ae di
    ((ag_rows w am_refl am_refl cn).mp ba) orig hit

#print axioms byb_align_filter
#print axioms byb_align_stride
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
