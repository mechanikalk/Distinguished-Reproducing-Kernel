import BYcReturn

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

/-- Run the retained and full cell scans at the same endpoint.
    A step of the first scan is always a step of the second. -/
theorem byd_bound_scan (w : rw_marked Q e o f M D P)
    (left : CountRead Q e o (BVLeft Q e o A B p F) n c s)
    (right : CountRead Q e o (BUHit Q e o A B p) m k v)
    (nm : SameRow Q n m) : Within Q e o c k := by
  refine left (fun x j _ => ∀ y r t, CountRead Q e o (BUHit Q e o A B p) y r t →
    SameRow Q x y → Within Q e o j r) ?_ ?_ m k v right nm
  · intro x j _ _ jo _ y r t other _
    exact ⟨r,(count_read_counts w other).2.1,an_swap w ((rc_add_zero w jo).mpr am_refl)⟩
  intro a x j u b d ha ih ax hit y r t other xy
  rcases count_read_cases other with ⟨yo,_⟩|⟨z,l,h,_,prev,zy,test⟩
  · exact (roc_live w ha ax (am_trans xy yo)).elim
  have jl := ih z l h prev (rc_injective w ax zy xy)
  rcases hit with ⟨yes,jb,_⟩|⟨_,jb,_⟩
  · rcases test with ⟨_,lr,_⟩|⟨no,_⟩
    · exact bds_harmonic_add w jl (bo_inside w) jb lr
    exact (no (bu_hit_move w yes.1 am_refl xy)).elim
  obtain ⟨g,hg,jg⟩ := jl
  have bl := (ag_rows w jb am_refl am_refl).mp jg
  rcases test with ⟨_,lr,_⟩|⟨_,lr,_⟩
  · exact within_trans w ⟨g,hg,bl⟩ ⟨e,count_one w,lr⟩
  exact ⟨g,hg,(ag_rows w am_refl am_refl lr).mp bl⟩

/-- A displacement lies between the full-grid trace minus i
    and p. The upper bound follows from nonnegative c + i. -/
theorem byd_bound_shift (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (hd : rc_count Q e o d)
    (ck : Within Q e o c k) (ci : IntrinsicSum Q c i d) (da : IntrinsicSum Q d a p)
    (kx : IntrinsicSum Q k x p) (xb : IntrinsicSum Q x b i) (box : Box Q e o b p) :
    Box Q e o a p := by
  have grp := an_group w
  obtain ⟨r,hr,dr|pr⟩ := rc_distance w hd hp
  · exact ⟨r,hr,⟨d,hd,an_swap w dr⟩,.inl (grp.cancel da dr am_refl)⟩
  obtain ⟨j,ki⟩ := grp.reversible.toProbeSum.total k i
  have pb := defect_assoc w kx xb ki
  have rb := be_skip w (an_swap w pr) (an_swap w pb)
    (bds_harmonic_add w ck (bo_inside w) ci ki)
  have ra := an_swap w (az_difference w da (grp.reversible.toProbeSum.zero (ra_origin w) p).2 pr)
  exact ⟨r,hr,within_trans w rb (bk_upper w box),.inr ra⟩

#print axioms byd_bound_scan
#print axioms byd_bound_shift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
