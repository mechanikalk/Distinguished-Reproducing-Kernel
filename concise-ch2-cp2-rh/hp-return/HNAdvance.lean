import HNRead

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a p : X}
variable {γ : Type} {Λ : γ → Prop} {δ : γ → γ}
variable {U₀ V₀ Y₀ Z₀ : γ → X → Prop}
variable {𝒞 : (γ → X → Prop) → Prop}

/-- The edge equations compare every combination of representatives.
    Fix the other entries and vary just one. Cancellation at the live
    multiplier and its adjoint recovers uniqueness on both sides. -/
theorem hn_advance_rows (w : rw_marked Q e o f M D P)
    (step : ∀ j, Λ j → Λ (δ j)) (np : ¬ SameRow Q p o)
    (move : HNMove Q e o Λ δ p U₀ V₀ Y₀ Z₀) :
    HNEq Q Λ U₀ U₀ ∧ HNEq Q Λ V₀ V₀ ∧ HNEq Q Λ Y₀ Y₀ ∧ HNEq Q Λ Z₀ Z₀ := by
  obtain ⟨hu,hv,hy,hz,rule⟩ := move
  have grp := an_group w
  refine ⟨?_,?_,?_,?_⟩
  · intro l hl a b ua ub
    obtain ⟨h,vh⟩ := hv l hl
    obtain ⟨y,yy⟩ := hy l hl
    obtain ⟨j,zj⟩ := hz l hl
    obtain ⟨x,ux⟩ := hu _ (step l hl)
    obtain ⟨r,_,_,pr,_,_,ra,aj⟩ := rule l hl a h y j x ua vh yy zj ux
    obtain ⟨s,_,_,ps,_,_,sb,bj⟩ := rule l hl b h y j x ub vh yy zj ux
    have nr := fun ro => np ((aq_star_zero w pr).mp ro)
    have rb := am_move w sb (am_star_congr w ps pr am_refl) am_refl am_refl
    exact (am_cancel w nr ra rb).mpr (grp.cancel (an_swap w aj) (an_swap w bj) am_refl)
  · intro l hl a b va vb
    obtain ⟨u,uu⟩ := hu l hl
    obtain ⟨y,yy⟩ := hy l hl
    obtain ⟨j,zj⟩ := hz l hl
    obtain ⟨x,ux⟩ := hu _ (step l hl)
    obtain ⟨_,_,_,_,pj,xa,_,_⟩ := rule l hl u a y j x uu va yy zj ux
    obtain ⟨_,_,_,_,pj',xb,_,_⟩ := rule l hl u b y j x uu vb yy zj ux
    exact grp.single ((ag_rows w (am_congr w pj pj' am_refl am_refl) am_refl am_refl).mp xa) xb
  · intro l hl a b ya yb
    obtain ⟨u,uu⟩ := hu l hl
    obtain ⟨h,vh⟩ := hv l hl
    obtain ⟨j,zj⟩ := hz l hl
    obtain ⟨x,ux⟩ := hu _ (step l hl)
    obtain ⟨_,_,_,pr,_,_,ru,ja⟩ := rule l hl u h a j x uu vh ya zj ux
    obtain ⟨_,_,_,ps,_,_,su,jb⟩ := rule l hl u h b j x uu vh yb zj ux
    have same := am_congr w ru su (am_star_congr w pr ps am_refl) am_refl
    exact grp.single ((ag_rows w same am_refl am_refl).mp ja) jb
  intro l hl a b za zb
  obtain ⟨u,uu⟩ := hu l hl
  obtain ⟨h,vh⟩ := hv l hl
  obtain ⟨y,yy⟩ := hy l hl
  obtain ⟨x,ux⟩ := hu _ (step l hl)
  obtain ⟨_,_,_,_,pa,ax,_,_⟩ := rule l hl u h y a x uu vh yy za ux
  obtain ⟨_,_,_,_,pb,bx,_,_⟩ := rule l hl u h y b x uu vh yy zb ux
  exact (am_cancel w np pa pb).mpr (grp.cancel (an_swap w ax) (an_swap w bx) am_refl)

/-- The supplied product table can use a different representative of
    its input from the one to which closure is applied. -/
theorem hn_advance_weight (w : rw_marked Q e o f M D P)
    (closed : HNClosed Q e o Λ δ 𝒞) (ra : Aligned Q e a)
    (u : 𝒞 U₀) (has : HNHas Λ U₀) (rows : HNEq Q Λ U₀ U₀) :
    𝒞 (HNTimes Q e o a U₀) := by
  refine closed.2.2.1 a U₀ _ ra u has ?_
  rintro l hl x y ux ⟨z,uz,az⟩
  exact am_move w az am_refl (rows l hl z x uz ux) am_refl

/-- First recover p times the discrepancy by subtracting the advanced
    input from the incoming reading. Invert the live multiplier and
    use the same discrepancy to recover the next vertex. -/
theorem hn_advance_move (w : rw_marked Q e o f M D P)
    (step : ∀ j, Λ j → Λ (δ j)) (rp : Aligned Q e p) (np : ¬ SameRow Q p o)
    (closed : HNClosed Q e o Λ δ 𝒞) (move : HNMove Q e o Λ δ p U₀ V₀ Y₀ Z₀)
    (u : 𝒞 U₀) (v : 𝒞 V₀) : 𝒞 Y₀ ∧ 𝒞 Z₀ := by
  obtain ⟨us,_,_,zs⟩ := hn_advance_rows w step np move
  obtain ⟨hu,hv,hy,hz,rule⟩ := move
  have shifted := hn_next step hu
  have grp := an_group w
  obtain ⟨n,en,_⟩ := grp.inverse e
  have rn := (an_axis w en).1
  have neg := hn_advance_weight w closed rn (closed.2.2.2 U₀ u) shifted
    (fun l hl => us _ (step l hl))
  have weighted : 𝒞 (HNTimes Q e o p Z₀) := by
    refine closed.2.1 _ _ _ v neg hv (hn_times w rn shifted) ?_
    rintro l hl h b t vh ⟨x,ux,nx⟩ ⟨j,zj,pj⟩
    obtain ⟨a,ua⟩ := hu l hl
    obtain ⟨y,yy⟩ := hy l hl
    obtain ⟨_,_,_,_,pk,kx,_,_⟩ := rule l hl a h y j x ua vh yy zj ux
    have xb := ad_right w grp en am_one_left nx am_zero_left
    exact (ag_rows w am_refl am_refl (am_congr w pk pj am_refl am_refl)).mp (ro_back w kx xb)
  have discrepancy : 𝒞 Z₀ := by
    obtain ⟨q,rq,_,_,_,qp,_⟩ := am_inverse w rp np
    refine closed.2.2.1 q _ _ rq weighted (hn_times w rp hz) ?_
    rintro l hl t j ⟨k,zk,pk⟩ zj
    have pj := am_move w pk am_refl (zs l hl k j zk zj) am_refl
    obtain ⟨_,qt,_⟩ := am_total w rq t
    exact am_move w qt am_refl am_refl
      (am_congr w (am_compose w qp pj qt) am_one_left am_refl am_refl)
  obtain ⟨r,rr,pr,_⟩ := am_star_total w rp
  have scaled := hn_advance_weight w closed rr u hu us
  refine ⟨closed.2.1 _ _ _ scaled discrepancy (hn_times w rr hu) hz ?_,discrepancy⟩
  rintro l hl b j y ⟨a,ua,ra⟩ zj yy
  obtain ⟨h,vh⟩ := hv l hl
  obtain ⟨x,ux⟩ := shifted l hl
  obtain ⟨_,_,_,ps,_,_,sa,sum⟩ := rule l hl a h y j x ua vh yy zj ux
  exact (ag_rows w (am_congr w sa ra (am_star_congr w ps pr am_refl) am_refl)
    am_refl am_refl).mp sum

#print axioms hn_advance_rows
#print axioms hn_advance_weight
#print axioms hn_advance_move
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
