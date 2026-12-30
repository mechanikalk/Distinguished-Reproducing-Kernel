import BYfScan
import BQHits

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

/-- The greater of zero and the signed observations strictly after d.
    Keep the actual position of a positive maximum. -/
theorem byi_top (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hk : Whole Q e o k) (hd : rc_count Q e o d) (hi : rc_count Q e o i) :
    ∃ v, rc_count Q e o v ∧
      (SameRow Q v o ∨ ∃ s u, rc_count Q e o s ∧ ¬ SameRow Q s o ∧ Smaller Q e o d s ∧
        Within Q e o s i ∧ G s u ∧ am_mul Q e o k u v) ∧
      ∀ s u x, rc_count Q e o s → ¬ SameRow Q s o → Smaller Q e o d s →
        Within Q e o s i → G s u → am_mul Q e o k u x → Within Q e o x v := by
  refine rc_induct hi (fun j => ∃ v, rc_count Q e o v ∧
      (SameRow Q v o ∨ ∃ s u, rc_count Q e o s ∧ ¬ SameRow Q s o ∧ Smaller Q e o d s ∧
        Within Q e o s j ∧ G s u ∧ am_mul Q e o k u v) ∧
      ∀ s u x, rc_count Q e o s → ¬ SameRow Q s o → Smaller Q e o d s →
        Within Q e o s j → G s u → am_mul Q e o k u x → Within Q e o x v) ?_ ?_
  · intro j jo
    refine ⟨o,rc_null am_refl,.inl am_refl,?_⟩
    rintro s _ _ hs ns _ ⟨l,hl,sl⟩
    exact (ns (ro_proper w (roc_nonnegative w hs) (roc_nonnegative w hl)
      ((ag_rows w am_refl am_refl jo).mp sl)).1).elim
  rintro i j hi ⟨v,hv,whereV,bound⟩ ij
  have hj := rc_succ hi ij
  have nj := roc_live w hi ij
  obtain ⟨a,read⟩ := data.1 j hj nj
  obtain ⟨y,ka,_⟩ := am_total w (am_star_axis w (whole_real w hk)) a
  have old : SameRow Q v o ∨ ∃ s u, rc_count Q e o s ∧ ¬ SameRow Q s o ∧ Smaller Q e o d s ∧
      Within Q e o s j ∧ G s u ∧ am_mul Q e o k u v := by
    rcases whereV with vo|⟨s,u,hs,ns,ds,si,g,ku⟩
    · exact .inl vo
    exact .inr ⟨s,u,hs,ns,ds,within_trans w si ⟨e,count_one w,ij⟩,g,ku⟩
  have choose : ∃ z, rc_count Q e o z ∧ Within Q e o v z ∧ (Smaller Q e o d j → Within Q e o y z) ∧
      (SameRow Q z o ∨ ∃ s u, rc_count Q e o s ∧ ¬ SameRow Q s o ∧ Smaller Q e o d s ∧
        Within Q e o s j ∧ G s u ∧ am_mul Q e o k u z) := by
    rcases bds_bound w (.inl hj) hd with dj|jd
    · rcases bds_bound w (whole_mul w hk (data.2.1 j a hj nj read) ka) hv with ⟨l,hl,_,vl⟩|yv
      · exact ⟨y,count_add w hv hl vl,⟨l,hl,vl⟩,fun _ => bo_inside w,
          .inr ⟨j,a,hj,nj,dj,bo_inside w,read,ka⟩⟩
      exact ⟨v,hv,bo_inside w,fun _ => yv,old⟩
    exact ⟨v,hv,bo_inside w,fun dj => (read_no_back w dj jd).elim,old⟩
  obtain ⟨z,hz,vz,yz,hit⟩ := choose
  refine ⟨z,hz,hit,?_⟩
  intro s u x hs ns ds sj gu ku
  rcases hs_row_cases w s j with eq|ne
  · have xy := am_congr w ku ka am_refl (data.2.2 s j u a hs ns eq gu read)
    exact within_trans w ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr xy⟩ (yz (bh_up w ds sj))
  exact within_trans w (bound s u x hs ns ds (bqh_back w ij sj ne) gu ku) vz

#print axioms byi_top
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
