import BYhAdd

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

variable {E₀ : Prop}

/-- For an arbitrary requested spacing restriction b, all the
    contributions already fit in one prefix with b times its length at
    most n. The induction may therefore append a new interval. -/
theorem byh_accum (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hz : Whole Q e o z)
    (two : IntrinsicSum Q e e δ) (four : am_mul Q e o δ δ φ)
    (sq : am_mul Q e o φ φ σ) (pulses : BYhPulse Q e o F z σ E₀)
    (hk : rc_count Q e o k) :
    ∀ b, rc_count Q e o b → ∃ d, rc_count Q e o d ∧ ¬ SameRow Q d o ∧
      ∀ n s c, rc_count Q e o n → Within Q e o d n → am_mul Q e o n n s → am_mul Q e o k s c →
        E₀ ∨ ∃ x m u y, rc_count Q e o x ∧ am_mul Q e o b x m ∧ Within Q e o m n ∧
          BOScan Q e o (BKAt Q e o F n) o x u ∧ am_mul Q e o z u y ∧ Within Q e o c y := by
  refine rc_induct hk (fun k => ∀ b, rc_count Q e o b →
    ∃ d, rc_count Q e o d ∧ ¬ SameRow Q d o ∧
      ∀ n s c, rc_count Q e o n → Within Q e o d n → am_mul Q e o n n s → am_mul Q e o k s c →
        E₀ ∨ ∃ x m u y, rc_count Q e o x ∧ am_mul Q e o b x m ∧ Within Q e o m n ∧
          BOScan Q e o (BKAt Q e o F n) o x u ∧ am_mul Q e o z u y ∧ Within Q e o c y) ?_ ?_
  · intro i io b hb
    refine ⟨e,count_one w,am_one_live w,?_⟩
    intro n s c hn _ _ ic
    exact .inr ⟨o,o,o,o,rc_null am_refl,am_zero_right w (cd_axis w hb),
      ⟨n,hn,((an_group w).reversible.toProbeSum.zero (ra_origin w) n).1⟩,
      bo_start am_refl am_refl,am_zero_right w (am_star_axis w (whole_real w hz)),
      ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr ((am_zero w ic).mpr (.inl io))⟩⟩
  intro i j hi prev ij b hb
  obtain ⟨a,d,r,h,g,ha,na,ba,aa,dd,sr,hh,low⟩ := pulses b hb
  have hd := count_add w ha ha aa
  have bd := within_trans w ba ⟨a,ha,aa⟩
  obtain ⟨p,hp,pd⟩ := cd_mul w (rc_succ (count_one w) two) hd
  obtain ⟨q,hq,nq,earlier⟩ := prev p hp
  obtain ⟨l,pq⟩ := (an_group w).reversible.toProbeSum.total p q
  have nl : ¬ SameRow Q l o := fun lo => nq (ro_proper w (roc_nonnegative w hq) (roc_nonnegative w hp)
    ((ag_rows w am_refl am_refl lo).mp (an_swap w pq))).1
  refine ⟨l,count_add w hp hq pq,nl,?_⟩
  intro n s c hn ln nn jc
  have pn := within_trans w ⟨q,hq,pq⟩ ln
  have qn := within_trans w ⟨p,hp,an_swap w pq⟩ ln
  obtain ⟨C,_,ic⟩ := cd_mul w hi (count_mul w hn hn nn)
  rcases earlier n s C hn qn nn ic with done|⟨y,u,v,t,hy,py',un,first,zv,ct⟩
  · exact .inl done
  rcases byh_add w data hz two four sq ha na aa dd sr hh low pd hn pn hy py' un first zv ct nn
      (ad_right w (an_group w) ij ic am_one_left jc) with done|⟨x,m,U,Y,hx,dx,mn,last,zU,cy⟩
  · exact .inl done
  obtain ⟨M,_,bx⟩ := cd_mul w hb hx
  exact .inr ⟨x,M,U,Y,hx,bx,within_trans w
    (be_mono w hx bd (aq_comm w bx (cd_axis w hx)) (aq_comm w dx (cd_axis w hx))) mn,last,zU,cy⟩

#print axioms byh_accum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
