import BZaRows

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

/-- For a prime p=t+1, the predecessor t is positive. Multiplying
    any count by p costs at most twice its product by t. -/
theorem bza_reduce_step (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (ht : rc_count Q e o t) (te : IntrinsicSum Q t e p) (two : IntrinsicSum Q e e u)
    (ha : rc_count Q e o a) (ta : am_mul Q e o t a c) (pa : am_mul Q e o p a d)
    (uc : am_mul Q e o u c b) : Within Q e o d b := by
  have nt : ¬ SameRow Q t o := fun to' =>
    hp.2.2.1 (am_rev ((rc_add_zero w to').mp (an_swap w te)))
  obtain ⟨x,_,ut⟩ := cd_mul w (rc_succ (count_one w) two) ht
  have px := bds_harmonic_add w (bo_inside w) (be_pos w ht nt) te ((ri_double w two).mp ut)
  exact be_mono w ha px (aq_comm w pa (cd_axis w ha))
    (aq_comm w (am_compose w ut ta uc) (cd_axis w ha))

/-- The two predecessor factors cost at most four in total.
    After the fourth-moment comparison, cancel the common p³. -/
theorem bza_reduce (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (ht : rc_count Q e o t) (te : IntrinsicSum Q t e p)
    (two : IntrinsicSum Q e e u) (three : IntrinsicSum Q u e g) (four : IntrinsicSum Q u u k)
    (twelve : am_mul Q e o k g q) (forty : am_mul Q e o k q z)
    (hv : rc_count Q e o v) (hl : rc_count Q e o l) (hs : rc_count Q e o s)
    (tv : am_mul Q e o t v l) (pl : am_mul Q e o p l j) (tj : am_mul Q e o t j b)
    (fs : am_mul Q e o k s a) (bound : Within Q e o b a)
    (pp : am_mul Q e o p p i) (pi : am_mul Q e o p i c)
    (pc : am_mul Q e o p c r) (pr : am_mul Q e o p r x) (xy : am_mul Q e o p x y)
    (vs : am_mul Q e o g y n) (upper : Within Q e o s n) (mp : am_mul Q e o z c m) :
    Within Q e o v m := by
  have hu := rc_succ (count_one w) two
  have hg := rc_succ hu three
  have hk := count_add w hu hu four
  have hj := count_mul w hp.1 hl pl
  have hb := count_mul w ht hj tj
  have hc := count_mul w hp.1 (count_mul w hp.1 hp.1 pp) pi
  have nc := aq_live w pi hp.2.1 (aq_live w pp hp.2.1 hp.2.1)
  obtain ⟨V,hV,pv⟩ := cd_mul w hp.1 hv
  obtain ⟨U,hU,pV⟩ := cd_mul w hp.1 hV
  obtain ⟨W,_,pU⟩ := cd_mul w hp.1 hU
  have cv := am_compose w pi (am_compose w pp pv pV) pU
  obtain ⟨L,_,ul⟩ := cd_mul w hu hl
  obtain ⟨J,_,uj⟩ := cd_mul w hu hj
  obtain ⟨R,hR,pj⟩ := cd_mul w hp.1 hj
  obtain ⟨S,_,uR⟩ := cd_mul w hu hR
  obtain ⟨T,hT,ub⟩ := cd_mul w hu hb
  obtain ⟨B,_,uT⟩ := cd_mul w hu hT
  have kb := am_compose w ((ri_double w two).mpr four) ub uT
  have first := bza_reduce_step w hp ht te two hv tv pv ul
  have mid := be_mono w hp.1 first pV (packet_commute w ul pl uj)
  have left := be_mono w hp.1 mid pU (packet_commute w uj pj uR)
  have last := bza_reduce_step w hp ht te two hj tj pj ub
  have wb := within_trans w left (be_mono w hu last uR uT)
  have cc := am_compose w pi (am_compose w pp pc pr) xy
  have hy := count_mul w hc hc cc
  obtain ⟨A,_,ka⟩ := cd_mul w hk (count_mul w hk hs fs)
  obtain ⟨H,hH,kn⟩ := cd_mul w hk (count_mul w hg hy vs)
  obtain ⟨D,_,kH⟩ := cd_mul w hk hH
  have zy := am_compose w forty (am_compose w twelve vs kn) kH
  have hz := count_mul w hk (count_mul w hk hg twelve) forty
  have wa := within_trans w wb (be_mono w hk bound kb ka)
  exact be_order w hc nc hv (count_mul w hz hc mp) cv (packet_commute w mp cc zy)
    (within_trans w wa (be_mono w hk (be_mono w hk upper fs kn) ka kH))

#print axioms bza_reduce_step
#print axioms bza_reduce
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
