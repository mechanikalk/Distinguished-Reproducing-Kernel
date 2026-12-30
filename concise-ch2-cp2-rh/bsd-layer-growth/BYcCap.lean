import BYbReturn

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

/-- Control the first scan of magnitudes at every endpoint, or
    return an actual violation or small signed total on that layer. -/
theorem byc_cap (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hm : rc_count Q e o m) (hk : rc_count Q e o k)
    (hβ : rc_count Q e o β) (bβ : Within Q e o b β)
    (cap : Box Q e o z m)
    (dom : ∀ n x a y, rc_count Q e o n → Within Q e o β n →
      BOTotal Q e o G n x → BOTotal Q e o (BSmSize Q e o G) n a →
      am_mul Q e o z x y → Smaller Q e o a y ∨ BYbSmall Q e o G m b) :
    ∃ c, rc_count Q e o c ∧ ∀ n u v, rc_count Q e o n →
      BOScan Q e o (BSmSize Q e o G) o n u → am_mul Q e o c n v →
      Within Q e o u v ∨ (BYbSmall Q e o G m b ∨ BXqSpike Q e o G k b) := by
  have plus := (an_group w).reversible.toProbeSum.total
  have sums := bo_sum_data w (bmag_size_data w data)
  obtain ⟨d,hd,early⟩ := bds_finite w sums hβ
  obtain ⟨p,two⟩ := plus e e
  have hp := rc_succ (count_one w) two
  obtain ⟨q,hq,four⟩ := cd_mul w hp hp
  obtain ⟨l,hl,mk⟩ := cd_mul w hm hk
  obtain ⟨r,hr,lq⟩ := cd_mul w hl hq
  obtain ⟨c,rd⟩ := plus r d
  have hc := count_add w hr hd rd
  refine ⟨c,hc,?_⟩
  intro n u v hn read cn
  rcases hs_row_cases w n o with no|nn
  · exact .inl ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr
      (am_trans (bk_empty w no read) (am_rev ((am_zero w cn).mpr (.inr no))))⟩
  rcases bsp_compare w hβ (.inl hn) with βn|⟨s,hs,_,ns⟩
  case inr =>
    exact .inl (within_trans w (bk_upper w (early n u hn nn ⟨s,hs,ns⟩ read))
      (within_trans w ⟨r,hr,an_swap w rd⟩
        (be_mono w hc (be_pos w hn nn) (am_one_right w (cd_axis w hc)) cn)))
  obtain ⟨N,twice⟩ := plus n n
  have hN := count_add w hn hn twice
  have pn := (ri_double w two).mpr twice
  have nN := aq_live w pn (ri_two_live w two) nn
  have βN := within_trans w βn ⟨n,hn,twice⟩
  have signed := bo_sum_data w (bo_sum_data w data)
  obtain ⟨x,total⟩ := signed.1 N hN nN
  obtain ⟨a,cost⟩ := (bo_sum_data w sums).1 N hN nN
  obtain ⟨y,zx,_⟩ := am_total w (bx_box_axis w cap) x
  rcases dom N x a y hN βN total cost zx with ⟨j,hj,_,aj⟩|small
  case inr => exact .inr (.inl small)
  obtain ⟨i,hi,sq⟩ := cd_mul w hN hN
  obtain ⟨t,ht,ki⟩ := cd_mul w hk hi
  rcases bhw_box w (signed.2.1 N x hN nN total) ht with fit|bad
  case inr => exact .inr (.inr ⟨N,x,i,t,hN,nN,within_trans w bβ βN,total,sq,ki,bad⟩)
  obtain ⟨g,_,mt⟩ := cd_mul w hm ht
  have yg := bk_upper w (bq_box_mul w cap fit zx mt)
  have hu := (biv_seen w read (fun _ _ _ _ _ hit => hit.1)).1
  obtain ⟨f₀,_,nu⟩ := cd_mul w hn hu
  obtain ⟨h,hh,n2⟩ := cd_mul w hn hn
  obtain ⟨δ,_,ch⟩ := cd_mul w hc hh
  have rh := am_compose w lq (aq_quad w pn pn four n2 sq) (am_compose w mk ki mt)
  have gδ := be_mono w hh ⟨d,hd,rd⟩ (aq_comm w rh (cd_axis w hh)) (aq_comm w ch (cd_axis w hh))
  exact .inl (be_order w hn nn hu (count_mul w hc hn cn) nu
    (packet_commute w cn n2 ch)
    (within_trans w (bul_mass w data hn read twice cost nu)
      (within_trans w ⟨j,hj,aj⟩ (within_trans w yg gδ))))

#print axioms byc_cap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
