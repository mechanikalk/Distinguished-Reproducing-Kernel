import RHPowersStep

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}
variable {A B C E F G H I J N R T U V W Y Z : X}

variable {α β γ δ μ ν ξ η ρ σ : X}

/-- Reading both coordinates recovers the trace. The first is
    G+(α−1)V, the second is U−αV. -/
theorem powers_diagonal (w : rw_marked Q e o f M D P)
    (ea : IntrinsicSum Q e a α) (ag : IntrinsicSum Q α γ o)
    (l : RadiusFlux Q e o a v g A) (m : Combination Q e o e γ u v B)
    (sum : IntrinsicSum Q A B t) : Diagonal Q u v g t := by
  have group := an_group w
  have total := group.reversible.toProbeSum.total
  obtain ⟨c,av,gc⟩ := l
  obtain ⟨_,q,eu,gv,uq⟩ := m
  have uq' := (ag_rows w (am_congr w eu am_one_left am_refl am_refl) am_refl am_refl).mp uq
  obtain ⟨p,αv,_⟩ := am_total w (an_sum_axis w am_unit (ad_axis w av) ea) v
  have vc := ad_right w group ea am_one_left av αv
  have pq := ad_right w group ag αv gv am_zero_left
  have bp := ro_back w uq' (an_swap w pq)
  obtain ⟨d,gd⟩ := group.reversible.onto g v
  have ad := defect_assoc w (an_swap w gc) gd (an_swap w vc)
  exact ⟨d,an_swap w gd,defect_assoc w (an_swap w sum) ad bp⟩

/-- Build the two actual columns after k uses of p. The simultaneous
    edge readings come from the selected pair at each predecessor. -/
theorem powers_columns (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n) (az : Aligned Q e z)
    (ea : IntrinsicSum Q e a α) (prod : am_mul Q e o α β n)
    (ar : am_mul Q e o a β r) (rz : IntrinsicSum Q r z a)
    (rb : Aligned Q e β) (ag : IntrinsicSum Q α γ o) (ck : rc_count Q e o k) :
    ∃ q u h v g A B, rpow_at Q e o p k q ∧ Columns Q e o S K L z q u h v g ∧
      rpow_at Q e o α k A ∧ rpow_at Q e o β k B ∧
      RadiusFlux Q e o a v g A ∧ Combination Q e o e γ u v B := by
  have group := an_group w
  have total := group.reversible.toProbeSum.total
  have zero := group.reversible.toProbeSum.zero (ra_origin w)
  have rp := gaussian_axis w hp.1
  have rn := norm_aligned w pn
  have rg := az_diff_axis w (ad_axis w prod) (am_null w) ag
  let Run (l : X) := ∃ q u h v g A B H, Gaussian Q e o i q ∧ ¬ SameRow Q q o ∧
    rpow_at Q e o p l q ∧ Columns Q e o S K L z q u h v g ∧
    rpow_at Q e o α l A ∧ rpow_at Q e o β l B ∧ RadiusFlux Q e o a v g A ∧
    Combination Q e o e γ u v B ∧ Combination Q e o e γ h g H ∧ RadiusFlux Q e o a B H o
  suffices done : Run k by
    obtain ⟨q,u,h,v,g,A,B,_,_,_,pq,path,ak,bk,flux,cu,_⟩ := done
    exact ⟨q,u,h,v,g,A,B,pq,path,ak,bk,flux,cu⟩
  refine rc_induct ck Run ?_ ?_
  · intro l lo
    obtain ⟨H,eg⟩ := total e γ
    obtain ⟨cu,ch⟩ := combine_start w am_unit rg eg
    exact ⟨e,e,e,o,e,e,e,H,(unit_one w hi).1,am_one_live w,rpow_null rp lo am_refl,
      (fun _ init _ => init),rpow_null (ad_axis w prod) lo am_refl,rpow_null rb lo am_refl,
      ⟨o,am_zero_right w (ad_axis w ar),(zero e).2⟩,cu,ch,
      a,am_one_right w (ad_axis w ar),an_swap w (az_rotate w (an_swap w ea) eg ag)⟩
  rintro l m _ ⟨q,u,h,v,g,A,B,H,gq,nq,pq,path,ak,bk,flux,cu,ch,ker⟩ lm
  obtain ⟨b,pb,_⟩ := am_total w rp q
  have edge := residual_prime_edge w hi eq k' l' hp gq nq pb pn
  obtain ⟨x,j,one⟩ := norm_step_total w az rn u h
  obtain ⟨y,t,two⟩ := norm_step_total w az rn v g
  obtain ⟨B',cx⟩ := combine_total w am_unit rg x y
  obtain ⟨H',cj⟩ := combine_total w am_unit rg j t
  obtain ⟨βB,ker'⟩ := powers_kernel w ea prod ar rz rb (combine_step w one two cu ch cx cj) ker
  obtain ⟨A',αA,_⟩ := am_total w (ad_axis w prod) A
  obtain ⟨_,βv,_⟩ := am_total w rb v
  exact ⟨b,x,j,y,t,A',B',H',gaussian_mul w hi hp.1 gq pb,aq_live w pb hp.2.1 nq,
    rpow_succ pq lm pb,columns_step path edge one two,rpow_succ ak lm αA,rpow_succ bk lm βB,
    (powers_update w ea prod ar rz two flux βv αA).2,cx,cj,ker'⟩

#print axioms powers_diagonal
#print axioms powers_columns
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
