import OPCubeIndex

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

/-- Three copies of the band product absorb every norm through the band
    unless one prime lies past the endpoint. In that case a single copy
    contains the whole complementary factor. -/
theorem op_band_absorb (w : rw_marked Q e o f M D P)
    (prod : OPRowProduct Q e o (OPResidueBand Q e o m) m a)
    (aa : am_mul Q e o a a l) (la : am_mul Q e o l a v)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o) (xm : Within Q e o x m)
    (xx : am_mul Q e o x x b) (be : IntrinsicSum Q b e n) :
    CountDvd Q e o n v ∨ ∃ p q, CountPrime Q e o p ∧ Smaller Q e o m p ∧
      rc_count Q e o q ∧ am_mul Q e o p q n ∧ Within Q e o q x ∧ CountDvd Q e o q a := by
  obtain ⟨hm,ha⟩ := op_row_counts w prod
  have all := (op_band_all w prod).2.1
  have hb := count_mul w hx hx xx
  have nn := roc_live w hb be
  have parts : (∀ p, CountPrime Q e o p → CountDvd Q e o p n → Within Q e o p x) ∨
      ∃ p, CountPrime Q e o p ∧ Smaller Q e o x p ∧ CountDvd Q e o p n := by
    refine count_prime_induction w (rc_succ hb be) nn (fun y =>
      (∀ p, CountPrime Q e o p → CountDvd Q e o p y → Within Q e o p x) ∨
      ∃ p, CountPrime Q e o p ∧ Smaller Q e o x p ∧ CountDvd Q e o p y) ?_ ?_
    · intro y ye
      left
      intro p hp py
      obtain ⟨t,ht,pt⟩ := cd_move w py am_refl ye
      exact (hp.2.2.1 (factor_one w hp.1 ht pt).1).elim
    intro p y z hp hy _ ih py
    rcases op_bound w hp.1 hx with px|xp
    · rcases ih with old|⟨r,hr,xr,ry⟩
      · left
        intro r hr rz
        rcases count_euclid w hr hp.1 hy py rz with rp|ry
        · exact within_trans w (divisor_within w hr.1 hp.2.1 rp) px
        exact old r hr ry
      exact .inr ⟨r,hr,xr,cd_trans w ry ⟨p,hp.1,aq_comm w py (cd_axis w hy)⟩⟩
    exact .inr ⟨p,hp,xp,y,hy,py⟩
  rcases parts with low|⟨p,hp,xp,q,hq,pq⟩
  · obtain ⟨i,p,k,u,hi,hp,hk,ip,uk,ix,px,kx⟩ := op_three_pieces w hx nx xx be low
    have nu : ¬ SameRow Q u o := fun uo => nn ((am_zero w uk).mpr (.inl uo))
    have ni : ¬ SameRow Q i o := fun io => nu ((am_zero w ip).mpr (.inl io))
    have nk : ¬ SameRow Q k o := fun ko => nn ((am_zero w uk).mpr (.inr ko))
    have ia := all i hi ni (within_trans w ix xm)
    have pa := all p hp.1 hp.2.1 (within_trans w px xm)
    have ka := all k hk nk (within_trans w kx xm)
    exact .inl (op_pair_dvd w hk ha (op_pair_dvd w hp.1 ha ia pa ip aa) ka uk la)
  have qx := (op_large w hx nx xx be hp xp hq pq).1
  have nq : ¬ SameRow Q q o := fun qo => nn ((am_zero w pq).mpr (.inr qo))
  have qa := all q hq nq (within_trans w qx xm)
  rcases op_bound w hp.1 hm with pm|mp
  · have nl := op_pair_dvd w hq ha (all p hp.1 hp.2.1 pm) qa pq aa
    exact .inl (cd_trans w nl ⟨a,ha,la⟩)
  exact .inr ⟨p,q,hp,mp,hq,pq,qx,qa⟩

#print axioms op_band_absorb
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
