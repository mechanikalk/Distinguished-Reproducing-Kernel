import BSimPrefix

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

/-- At the observed cell n+1 the preceding scan ends strictly
    before p squared. Its nonzero positions therefore only read
    cofactors below p, even for the complementary sign. -/
theorem bsim_at (w : rw_marked Q e o f M D P)
    (data : BOData Q e o H) (fac : BBFactors Q e o H)
    (loss : BOrLoss Q e o A B h F G c p a n) (pv : H p v)
    (l : BKAt Q e o H n p x)
    (r : BKAt Q e o (fun q z => ∃ t, am_mul Q e o p q t ∧ H t z) n p y) :
    am_mul Q e o v x y := by
  obtain ⟨hp,_,_,_,_,t,m,_,_,_,_,_,_,nt,pp,seen,_⟩ := loss
  have col := bb_pass_data w data hp.1 hp.2.1
  have out := bk_stride w col hp.1 hp.2.1
  have av := am_star_axis w (whole_real w (data.2.1 p v hp.1 hp.2.1 pv))
  refine bsim_prefix (F := BOScan Q e o (BKStride Q e o H p) o) w
    (bo_sum_data w out) av ?_ l r
  intro i a b _ _ hi L R
  refine bsim_prefix w out av ?_ L R
  intro d u z hd nd di du dz
  rcases du with ⟨q,hq,pq,qu⟩|⟨miss,uo⟩
  · have nq := fun qo => nd ((am_zero w pq).mpr (.inr qo))
    have clean : ¬ CountDvd Q e o p q := by
      intro hit
      have md := be_mono w hp.1 (divisor_within w hp.1 nq hit) pp pq
      exact read_no_back w ⟨e,count_one w,am_one_live w,nt⟩
        (within_trans w seen.2.2.1 (within_trans w md (within_trans w di hi)))
    obtain ⟨b,j,pj,jb⟩ := col.1 q hq nq
    have ub := fac p e p q j v u b hp (rpow_one w (cd_axis w hp.1)) hq clean pj pv qu jb
    exact am_move w ub am_refl am_refl
      (out.2.2 d d b z hd nd am_refl (.inl ⟨q,hq,pq,j,pj,jb⟩) dz)
  exact am_move w (am_zero_right w av) am_refl (am_rev uo)
    (out.2.2 d d o z hd nd am_refl (.inr ⟨miss,am_refl⟩) dz)

#print axioms bsim_at
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
