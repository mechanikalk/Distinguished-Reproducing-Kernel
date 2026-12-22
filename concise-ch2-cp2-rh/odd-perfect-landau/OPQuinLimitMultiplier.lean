import OPQuinLimitPrime

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Four successors connect twice seven to twice nine, passing
    through three times five, the square of four and its successor. -/
theorem op_quin_steps {F N U E : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (five : IntrinsicSum Q l e F) (tt : am_mul Q e o t t N)
    (fifteen : am_mul Q e o t F U) (de : am_mul Q e o d N E) :
    ∃ S R G I, IntrinsicSum Q t l S ∧ IntrinsicSum Q S S R ∧ IntrinsicSum Q R e U ∧
      IntrinsicSum Q U e G ∧ am_mul Q e o l l G ∧ IntrinsicSum Q G e I ∧ IntrinsicSum Q I e E := by
  have law := an_group w
  have plus := law.reversible.toProbeSum.total
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  obtain ⟨S,seven⟩ := plus t l
  obtain ⟨R,ss⟩ := plus S S
  obtain ⟨G,_,ll⟩ := cd_mul w hl hl
  obtain ⟨I,gi⟩ := plus G e
  have td := az_rotate w four two five
  have dd := op_four w two three four
  have fd := bezout_translate w ((ri_double w two).mp dd) td seven
  obtain ⟨b,_,df⟩ := cd_mul w hd (rc_succ hl five)
  have br := ag_distrib w fd df dd ((ri_double w two).mpr ss)
  have ru := bezout_translate w five br (ad_right w law three df am_one_left fifteen)
  obtain ⟨c,_,tl⟩ := cd_mul w ht hl
  have cu := ag_distrib w five tl (am_one_right w (cd_axis w ht)) fifteen
  have ug := bezout_translate w four cu (ad_right w law four tl am_one_left ll)
  obtain ⟨a,_,ta⟩ := cd_mul w ht hd
  have at' := ag_distrib w three ta (am_one_right w (cd_axis w ht)) tt
  have ue := bezout_translate w at' (ag_distrib w td tt ta fifteen) ((ri_double w two).mp de)
  exact ⟨S,R,G,I,seven,ss,ru,ug,ll,gi,bezout_translate w three (az_rotate w ug two gi) ue⟩

/-- Fifteen fails the complementary test, sixteen supplies a
    forbidden factor of four, and seventeen is prime. -/
theorem op_quin_multiplier {F N E : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (five : IntrinsicSum Q l e F) (tt : am_mul Q e o t t N) (de : am_mul Q e o d N E)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (pa : CountDvd Q e o p a)
    (base : DivisorRead Q e o m j u) (am : am_mul Q e o a m n)
    (free : ¬ CountDvd Q e o p m) (hv : rc_count Q e o v) (av : am_mul Q e o a v u) :
    Within Q e o E v := by
  have ht := rc_succ (rc_succ (count_one w) two) three
  have hl := rc_succ ht four
  obtain ⟨U,_,tf⟩ := cd_mul w ht (rc_succ hl five)
  obtain ⟨S,R,G,I,seven,ss,ru,ug,ll,gi,ie⟩ := op_quin_steps w two three four five tt tf de
  have rv := op_fort_multiplier w two three four five tt seven ss read odd perfect hp pow pa base am free hv av
  obtain ⟨x,hx,ux⟩ := op_many_succ w rv ru
  have nx : ¬ SameRow Q x o := fun xo =>
    op_quin_exclude w two three four five tf read odd perfect hp pow pa base am free
      (am_move w (aq_comm w av (cd_axis w hv)) (am_rev ((rc_add_zero w xo).mp ux)) am_refl am_refl)
  obtain ⟨y,hy,gy⟩ := op_many_succ w (show Smaller Q e o U v from ⟨x,hx,nx,ux⟩) ug
  have miss := (op_multiplier_five w two three four five read odd perfect hp pow base am free hv av).2
  have ny : ¬ SameRow Q y o := fun yo => miss
    ⟨l,hl,am_move w ll am_refl am_refl ((rc_add_zero w yo).mp gy)⟩
  obtain ⟨z,hz,iz⟩ := op_many_succ w (show Smaller Q e o G v from ⟨y,hy,ny,gy⟩) gi
  refine op_many_succ w (show Smaller Q e o I v from ⟨z,hz,?_,iz⟩) ie
  intro zo
  have ai := am_move w av am_refl (am_rev ((rc_add_zero w zo).mp iz)) am_refl
  exact op_span_not_prime w two three four five read odd perfect hp pow base am free ai
    (op_quin_seventeen w two three four five ll gi)

#print axioms op_quin_steps
#print axioms op_quin_multiplier
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
