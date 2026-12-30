import BYbGain
import BYbAlign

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

/-- Use both old cutoffs of the same signed row. Each satisfies
    the same lower comparison with the same orientation. -/
theorem byb_fresh (w : rw_marked Q e o f M D P) {R₀ : Prop}
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hp : CountPrime Q e o p) (pt : ¬ CountDvd Q e o p t)
    (ph : ¬ CountDvd Q e o p h) (blank : BUCoeff Q e o A B h p o)
    (prod : am_mul Q e o p t s) (pp : am_mul Q e o p p d)
    (tt : am_mul Q e o t t l) (dl : am_mul Q e o d l g)
    (hJ : rc_count Q e o J) (nJ : ¬ SameRow Q J o) (Jb : IntrinsicSum Q J e b)
    (hk : rc_count Q e o k) (hz : Aligned Q e z)
    (pe : IntrinsicSum Q p e q) (qk : am_mul Q e o q k a) (pz : am_mul Q e o p z c)
    (old : BYbRate Q e o (BSpRough Q e o t (BUCoeff Q e o A B h)) l z k b N R₀) :
    BYbRate Q e o (BSpRough Q e o s (BUCoeff Q e o A B h)) g c a b N R₀ := by
  intro y n r x u v z' hy by' hn nn nr gy lim new rr au cx
  have hd := count_mul w hp.1 hp.1 pp
  have nd := aq_live w pp hp.2.1 hp.2.1
  have hl := count_mul w ht ht tt
  have nl := aq_live w tt nt nt
  obtain ⟨j,hj,ly⟩ := cd_mul w hl hy
  have dj := bhc_assoc w dl ly gy
  have yj := be_mono w hy (be_pos w hl nl) (am_one_right w (cd_axis w hy))
    (aq_comm w ly (cd_axis w hy))
  have bj := within_trans w by' yj
  have nj : ¬ SameRow Q j o := by
    intro jo
    obtain ⟨a,ha,ba⟩ := bj
    exact roc_live w hJ Jb (ro_proper w (roc_nonnegative w (rc_succ hJ Jb))
      (roc_nonnegative w ha) ((ag_rows w am_refl am_refl jo).mp ba)).1
  obtain ⟨i,hi,ij⟩ := (rc_cases hj).resolve_left nj
  have ni : ¬ SameRow Q i o := by
    intro io
    obtain ⟨a,ha,Ja⟩ := be_skip w Jb ij bj
    exact nJ (ro_proper w (roc_nonnegative w hJ) (roc_nonnegative w ha)
      ((ag_rows w am_refl am_refl io).mp Ja)).1
  have jr := be_mono w hj (be_pos w hd nd) (am_one_right w (cd_axis w hj))
    (aq_comm w dj (cd_axis w hj))
  obtain ⟨m,hm,dy⟩ := cd_mul w hd hy
  have lm := bhc_assoc w (aq_comm w dl (cd_axis w hl)) dy gy
  have ym := be_mono w hy (be_pos w hd nd) (am_one_right w (cd_axis w hy))
    (aq_comm w dy (cd_axis w hy))
  have src := bo_sum_data w (bsp_rough_data w (bu_reading w hA hB mask).1 ht nt)
  obtain ⟨X₀,left⟩ := bo_exists w src (rc_null am_refl) hn
  obtain ⟨Y₀,right⟩ := bo_exists w src (rc_null am_refl) hi
  obtain ⟨α,_,jj⟩ := cd_mul w hj hj
  obtain ⟨β,ku,_⟩ := am_total w (cd_axis w hk) u
  obtain ⟨γ,kα,_⟩ := am_total w (cd_axis w hk) α
  obtain ⟨δ,zX,_⟩ := am_total w hz X₀
  obtain ⟨η,zY,_⟩ := am_total w hz Y₀
  rcases old m n r X₀ u β δ hm (within_trans w by' ym) hn nn nr lm lim left rr ku zX with big|done
  case inr => exact .inr done
  rcases old y i j Y₀ α γ η hy by' hi ni ij ly (within_trans w jr lim) right jj kα zY with small|done
  case inr => exact .inr done
  obtain ⟨θ,hθ,cube⟩ := cd_mul w hp.1 hd
  obtain ⟨ι,θY,_⟩ := am_total w (cd_axis w hθ) Y₀
  have add := byb_align w hA hB mask ht nt hp pt ph blank prod pp cube hi ni ij hn nr dj
    left right new θY
  exact .inl (byb_gain w hp.1 hz pp cube dj pe qk pz θY add rr jj ku kα zX zY big small au cx)

#print axioms byb_fresh
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
