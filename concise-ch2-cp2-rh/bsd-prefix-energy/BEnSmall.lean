import BEnRead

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
variable {E₀ : X → Prop}

/-- Compare the sum of the squared signed prefixes with the endpoint
    times the square of the same clearing count. -/
def BEnSmall (Q : X → X → Prop) (e o : X) (G : X → X → Prop) : Prop :=
  ∀ k, rc_count Q e o k → ¬ SameRow Q k o → ∃ b, rc_count Q e o b ∧
    ∀ n l v h g x y z, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n →
      rc_count Q e o l → ¬ SameRow Q l o → BACovers Q e o n l →
      BEnRead Q e o G n l v h g → am_mul Q e o k g x →
      am_mul Q e o l n y → am_mul Q e o l y z → Within Q e o x z

/-- Use the energy bound at (2k)². Both terms in the estimate for the
    absolute prefixes are then bounded by l² n. Cancel the common 2l. -/
theorem ben_small (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (small : BEnSmall Q e o G) : BPzSmall Q e o G := by
  intro k hk nk
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨t,two⟩ := plus e e
  have ht := rc_succ (count_one w) two
  have nt := ri_two_live w two
  obtain ⟨b,hb,tk⟩ := cd_mul w ht hk
  have nb := aq_live w tk nt nk
  obtain ⟨s,hs,bb⟩ := cd_mul w hb hb
  obtain ⟨d,hd,late⟩ := small s hs (aq_live w bb nb nb)
  refine ⟨d,hd,?_⟩
  intro n l h x y hn nn dn hl nl cover cost kh ln
  obtain ⟨v,h',g,read,_,_⟩ := ben_read w data hn cover
  obtain ⟨C',hC,early⟩ := bpz_early w data hs hn
  obtain ⟨c,hc,lc⟩ := cd_mul w hl hC
  have cap : ∀ i a z, rc_count Q e o i → Within Q e o i n →
      BOTotal Q e o (BSpSlice Q e o G l) i a → am_mul Q e o s a z → Box Q e o z c := by
    intro i a z hi hiN ia sa
    obtain ⟨u,scan,box⟩ := bpz_prefix w data hl hi
      (fun j hj nj ji => cover j hj nj (within_trans w ji hiN)) ia
    obtain ⟨q,su,_⟩ := am_total w (cd_axis w hs) u
    exact be_extent w (early i l u q c hiN hl scan su lc)
      (bq_box_mul w (be_self w hs) box sa su)
  obtain ⟨m,_,bl⟩ := cd_mul w hb hl
  obtain ⟨r,_,ll⟩ := cd_mul w hl hl
  obtain ⟨p,a,g₁,h₁,_,_,_,_,u,q,f₁,j,_,hh,_,_,_,eg,wh,_,_,_,_,sg,_,mh,rn,fu,qj⟩ :=
    ben_run (F:=BSpSlice Q e o G l) w hb hl hc bb bl ll (fun _ _ _ _ => ben_slice w) cap read.1
  have he := bpz_absolute w data cost wh
  have ge := ben_square_same w data read.2.2 eg
  have kh' := am_move w kh am_refl he am_refl
  have hx := count_mul w hk hh kh'
  have hy := count_mul w hl hn ln
  obtain ⟨z,hz,ly⟩ := cd_mul w hl hy
  have uz := late n l v h' g u y z hn nn dn hl nl cover read
    (am_move w sg am_refl (am_rev ge) am_refl) ln ly
  have rz := am_compose w ll ln ly
  have fz := am_congr w rn rz am_refl am_refl
  obtain ⟨w₁,zz⟩ := plus z z
  have jw := bds_harmonic_add w (bo_inside w) uz
    ((ag_rows w fz am_refl am_refl).mp fu) zz
  obtain ⟨i,_,bh⟩ := cd_mul w hb hh
  have tx := bhc_assoc w tk kh' bh
  have li := bhc_assoc w (aq_comm w bl (cd_axis w hl)) bh mh
  obtain ⟨a',ha,lx⟩ := cd_mul w hl hx
  have ta := packet_commute w lx tx li
  exact be_order w hl nl hx hy lx ly
    (be_order w ht nt ha hz ta ((ri_double w two).mpr zz) (within_trans w qj jw))

#print axioms BEnSmall
#print axioms ben_small
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
