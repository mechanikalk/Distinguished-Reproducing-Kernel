import BYkForce
import BYkSplit
import BYjMark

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

/-- A fixed mark with nonintegral ordinate. The prime exclusion is
    arbitrary, provided the marked row is defined at every positive input. -/
theorem byk_mark (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (old : BCrSmall Q e o (BODiv Q e o G))
    (hy : ZRational Q e o y) (ny : ¬ Whole Q e o y)
    (ht : rc_count Q e o h) (nt : ¬ SameRow Q h o)
    (coeff : BOData Q e o (BYjMark Q e o h x y))
    (alt : BOData Q e o R) (out : BOData Q e o W)
    (split : BYkSplit Q e o G (BYjMark Q e o h x y) R W)
    (small : BCrSmall Q e o W)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (miss : ∀ q t, CountPrime Q e o q → CountDvd Q e o q d → ¬ BVCell Q e o q x y t)
    (da : BODiv Q e o G d a) (db : R d b) : SameRow Q a b := by
  obtain ⟨k,hk,_,all⟩ := byk_width w hy ny
  refine byk_force w (bo_repeat_data w data) alt coeff (byj_mark_weight w) hd nd ?_ hk
    (bv_map (bv_join w (bv_keep ht nt) all) ?_) old
    (bds_data w data (byj_rest w coeff (count_one w))) out (byk_split w data coeff) split small da db
  · rintro q t hp qd (⟨_,cell⟩|⟨_,to'⟩)
    · exact (miss q t hp qd cell).elim
    exact to'
  rintro p hp ⟨keep,wide⟩
  obtain ⟨t,pt⟩ := coeff.1 p hp.1 hp.2.1
  refine ⟨t,pt,?_⟩
  rcases pt with ⟨_,cell⟩|⟨skip,_⟩
  · exact fun q u => wide x t q u cell
  exact (skip ⟨hp,keep⟩).elim

/-- An absent mark through l makes every trial give the actual entries
    through l. No bound on the trial or its output enters. -/
theorem byk_early (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (coeff : BOData Q e o (BYjMark Q e o h x y))
    (alt : BOData Q e o R)
    (split : BYkSplit Q e o G (BYjMark Q e o h x y) R W)
    (miss : ∀ q t, CountPrime Q e o q → Within Q e o q l → ¬ BVCell Q e o q x y t)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (nl : Within Q e o n l)
    (na : BODiv Q e o G n a) (nb : W n b) : SameRow Q a b := by
  have src := bo_repeat_data w data
  obtain ⟨v,nv⟩ := (bds_data w data (byj_rest w coeff (count_one w))).1 n hn nn
  obtain ⟨u,nu⟩ := (bds_data w src coeff).1 n hn nn
  obtain ⟨r,nr⟩ := (bds_data w alt coeff).1 n hn nn
  have zero : ∀ q t, Within Q e o q l → BYjMark Q e o h x y q t → SameRow Q t o := by
    rintro q t ql (⟨keep,cell⟩|⟨_,to'⟩)
    · exact (miss q t keep.1 ql cell).elim
    exact to'
  have ur : SameRow Q u r := by
    refine bo_prefix w am_refl ?_ nu nr am_refl
    rintro q p g s hq nq qn qp ⟨i,j,qi,_,ij⟩ ⟨t,z,pt,_,tz⟩
    have io := zero q i (within_trans w qn nl) qi
    have to' := am_trans (am_rev (coeff.2.2 q p i t hq nq qp qi pt)) io
    exact am_trans ((am_zero w ij).mpr (.inl io)) (am_rev ((am_zero w tz).mpr (.inl to')))
  have ua := byk_split w data coeff n v u a hn nn nv nu na
  exact (an_group w).single ((ag_rows w am_refl ur am_refl).mp ua) (split n v r b hn nn nv nr nb)

#print axioms byk_mark
#print axioms byk_early
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
