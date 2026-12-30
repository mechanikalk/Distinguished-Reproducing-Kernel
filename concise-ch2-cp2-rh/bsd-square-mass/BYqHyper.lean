import BYpModel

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


/-- For x + y = z the same whole entries give z² + (x − y)² =
    2(x² + y²). If y² ≤ d and 4d ≤ z² then d ≤ x². -/
theorem byq_hyper_gap (w : rw_marked Q e o f M D P)
    (hx : Whole Q e o x) (hy : Whole Q e o y) (xy : IntrinsicSum Q x y z)
    (xx : am_mul Q e o x x a) (yy : am_mul Q e o y y b) (zz : am_mul Q e o z z c)
    (hd : rc_count Q e o d) (two : IntrinsicSum Q e e t) (tt : am_mul Q e o t t r)
    (rd : am_mul Q e o r d s) (small : Within Q e o b d) (large : Within Q e o s c) :
    Within Q e o d a := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨n,yn⟩ := grp.reversible.onto y o
  obtain ⟨m,ym⟩ := grp.reversible.onto y x
  have hm := whole_add w hx (whole_neg w hy yn) (ro_back w (an_swap w ym) yn)
  obtain ⟨k,mm,_⟩ := am_total w (am_star_axis w (whole_real w hm)) m
  obtain ⟨l,ab⟩ := plus a b
  obtain ⟨i,ll⟩ := plus l l
  have ci : Within Q e o c i := ⟨k,whole_square w hm mm,
    interval_parallelogram w ⟨x,whole_real w hx,xx⟩ ⟨y,whole_real w hy,yy⟩ xy ym
      ⟨z,whole_real w (whole_add w hx hy xy),zz⟩ ⟨m,whole_real w hm,mm⟩ ab ll⟩
  obtain ⟨u,dd⟩ := plus d d
  have hl := count_add w (whole_square w hx xx) (whole_square w hy yy) ab
  have ul := be_order w (rc_succ (count_one w) two) (ri_two_live w two)
    (count_add w hd hd dd) hl (bhc_assoc w tt ((ri_double w two).mpr dd) rd)
    ((ri_double w two).mpr ll) (within_trans w large ci)
  obtain ⟨v,ad⟩ := plus a d
  exact be_skip w dd ad (within_trans w ul (bds_harmonic_add w (bo_inside w) small ab ad))

/-- At the next column step z + px = uy, the previous bound gives
    (px)² ≤ p y² while the prime bound gives 4p y² ≤ (uy)². -/
theorem byq_hyper_step (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (hx : Whole Q e o x) (hy : Whole Q e o y)
    (hz : Whole Q e o z) (uu : am_mul Q e o u u v)
    (two : IntrinsicSum Q e e t) (tt : am_mul Q e o t t r)
    (rp : am_mul Q e o r p s) (large : Within Q e o s v)
    (px : am_mul Q e o p x k) (uy : am_mul Q e o u y l) (next : IntrinsicSum Q z k l)
    (xx : am_mul Q e o x x a) (yy : am_mul Q e o y y b) (zz : am_mul Q e o z z c)
    (pa : am_mul Q e o p a i) (pb : am_mul Q e o p b j) (old : Within Q e o i b) :
    Within Q e o j c := by
  have hb := whole_square w hy yy
  have hj := count_mul w hp hb pb
  obtain ⟨q,_,pp⟩ := cd_mul w hp hp
  obtain ⟨m,_,pi'⟩ := cd_mul w hp (count_mul w hp (whole_square w hx xx) pa)
  obtain ⟨n,sb,_⟩ := am_total w (am_star_axis w (rc_self w hb)) s
  obtain ⟨d,vb,_⟩ := am_total w (am_star_axis w (rc_self w hb)) v
  have bs := aq_comm w sb (am_closed w rp (cd_axis w hp))
  have bv := aq_comm w vb (am_closed w uu (ad_axis w uu))
  exact byq_hyper_gap w hz (whole_mul w (.inl hp) hx px) next zz
    (rr_square_product w pp xx px (am_compose w pp pa pi'))
    (rr_square_product w uu yy uy bv) hj two tt (bhc_assoc w rp pb bs)
    (be_mono w hp old pi' pb) (be_mono w hb large sb vb)

/-- In a kept prime column with 4p ≤ F(p)², each step increases the
    square by at least a factor p, starting at the unit reading. -/
theorem byq_hyper (w : rw_marked Q e o f M D P)
    (law : BULaw Q e o (BULocal Q e o A B h)) (hp : CountPrime Q e o p)
    (keep : ¬ CountDvd Q e o p h) (coeff : BUCoeff Q e o A B h p u)
    (uu : am_mul Q e o u u v) (two : IntrinsicSum Q e e t) (tt : am_mul Q e o t t r)
    (rp : am_mul Q e o r p s) (large : Within Q e o s v)
    (pow : rpow_at Q e o p j a) (hit : BUCoeff Q e o A B h a x)
    (xx : am_mul Q e o x x b) : Within Q e o a b := by
  have data := bu_data w law
  have ht := rc_succ (count_one w) two
  have hr := count_mul w ht ht tt
  have nr := aq_live w tt (ri_two_live w two) (ri_two_live w two)
  have ps := be_mono w hp.1 (be_pos w hr nr) (am_one_right w (cd_axis w hp.1))
    (aq_comm w rp (cd_axis w hp.1))
  refine (rpow_induct pow (fun _ d => ∀ x a, BUCoeff Q e o A B h d x →
    am_mul Q e o x x a → Within Q e o d a ∧
    ∀ m y b i, am_mul Q e o p d m → BUCoeff Q e o A B h m y →
      am_mul Q e o y y b → am_mul Q e o p a i → Within Q e o i b)
    ?_ ?_ x b hit xx).1
  · intro _ d _ de x a dx xx
    have ex := data.2.2 e d e x (count_one w) (am_one_live w) (am_rev de)
      (bu_start am_refl am_refl) dx
    have ea := am_congr w am_one_left xx ex ex
    refine ⟨⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_trans de ea)⟩,?_⟩
    intro m y b i pd my yy pa
    have pm := am_congr w (am_one_right w (cd_axis w hp.1)) pd am_refl (am_rev de)
    have uy := data.2.2 p m u y hp.1 hp.2.1 pm coeff my
    have pi' := am_congr w (am_one_right w (cd_axis w hp.1)) pa am_refl ea
    have vb := am_congr w uu yy uy uy
    exact within_trans w ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev pi')⟩
      (within_trans w (within_trans w ps large) ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr vb⟩)
  intro _ _ d m prev ih _ pd y b my yy
  have hd := bmo_count w hp.1 prev
  have nd := bmo_live w hp.2.1 prev
  have hm := count_mul w hp.1 hd pd
  have nm := aq_live w pd hp.2.1 nd
  obtain ⟨x,dx⟩ := data.1 d hd nd
  have hx := data.2.1 d x hd nd dx
  obtain ⟨a,xx,_⟩ := am_total w (am_star_axis w (whole_real w hx)) x
  obtain ⟨i,_,pa⟩ := cd_mul w hp.1 (whole_square w hx xx)
  obtain ⟨da,step⟩ := ih x a dx xx
  have ib := step m y b i pd my yy pa
  refine ⟨within_trans w (be_mono w hp.1 da pd pa) ib,?_⟩
  intro n z c j pm nz zz pb
  obtain ⟨_,_,px,uy,next⟩ := be_column_pair w law hp keep coeff hd pd pm dx my nz
  exact byq_hyper_step w hp.1 hx (data.2.1 m y hm nm my)
    (data.2.1 n z (count_mul w hp.1 hm pm) (aq_live w pm hp.2.1 nm) nz)
    uu two tt rp large px uy next xx yy zz pa pb ib

#print axioms byq_hyper_gap
#print axioms byq_hyper_step
#print axioms byq_hyper
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
