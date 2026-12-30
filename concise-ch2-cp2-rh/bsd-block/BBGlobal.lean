import BBBound
import BBSquare
import BBFactor

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop} {G : X → X → Prop}
variable {e o f b c k m n p s t u x : X}

/-- Every prime of n below the threshold s occurs in b. -/
def BBGlobalCover (Q : X → X → Prop) (e o s b n : X) : Prop :=
  ∀ p, CountPrime Q e o p → CountDvd Q e o p n →
    CountDvd Q e o p b ∨ Within Q e o s p

/-- Removing the full power of p from n leaves no p in m.
    Removing just one copy from b still covers all small primes of m. -/
theorem bb_global_drop (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (pm : ¬ CountDvd Q e o p m) (mn : CountDvd Q e o m n)
    (nb : ¬ SameRow Q b o) (pb : CountDvd Q e o p b)
    (tu : IntrinsicSum Q t e u) (bu : Within Q e o b u)
    (cover : BBGlobalCover Q e o s b n) :
    ∃ a, rc_count Q e o a ∧ ¬ SameRow Q a o ∧ Within Q e o a t ∧
      BBGlobalCover Q e o s a m := by
  obtain ⟨a,ha,pa⟩ := pb
  have na := fun ao => nb ((am_zero w pa).mpr (.inr ao))
  have ap := aq_comm w pa (cd_axis w ha)
  have lt := cd_drop w ha hp.1 nb ap hp.2.2.1
  have ab := divisor_within w ha nb ⟨p,hp.1,ap⟩
  have small := bqh_back w tu (within_trans w ab bu) (fun au =>
    read_no_back w lt (within_trans w bu
      ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev au)⟩))
  refine ⟨a,ha,na,small,?_⟩
  intro q hq qm
  rcases cover q hq (cd_trans w qm mn) with qb|sq
  · refine .inl ((count_euclid w hq hp.1 ha pa qb).resolve_left ?_)
    rintro ⟨d,hd,qd⟩
    have de := (hp.2.2.2 q d hq.1 hd qd).resolve_left hq.2.2.1
    have qp := am_congr w (am_one_right w (cd_axis w hq.1)) qd am_refl (am_rev de)
    exact pm (cd_move w qm qp am_refl)
  exact .inr sq

theorem bb_global_unit (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (ne : SameRow Q n e) (read : BLWeight Q e o G n x) : BBCube Q e o k n x := by
  have xe := (bl_data w data).2.2 n e x e hn nn ne read (bl_weight_one w)
  intro a b d t xx sq cub kd
  have ae := am_congr w xx am_one_left xe xe
  have be := am_congr w sq am_one_left ne ne
  have de := am_congr w cub am_one_left ne be
  have tk := am_congr w kd (am_one_right w (cd_axis w hk)) am_refl de
  obtain ⟨r,hr,er⟩ := be_pos w hk nk
  exact ⟨r,hr,(ag_rows w (am_rev ae) am_refl (am_rev tk)).mp er⟩

/-- A single multiplier works for every cover through t, regardless
    of how many large primes occur, or how often any prime occurs. -/
theorem bb_global_through (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (factor : BBFactors Q e o (BLWeight Q e o G))
    (hc : rc_count Q e o c) (nc : ¬ SameRow Q c o) (bound : BBLocal Q e o c G)
    (cc : am_mul Q e o c c s) (ht : rc_count Q e o t) :
    ∃ k, rc_count Q e o k ∧ ¬ SameRow Q k o ∧
      ∀ b, rc_count Q e o b → ¬ SameRow Q b o → Within Q e o b t →
      ∀ n x, rc_count Q e o n → ¬ SameRow Q n o →
        BLWeight Q e o G n x → BBGlobalCover Q e o s b n → BBCube Q e o k n x := by
  have hs := count_mul w hc hc cc
  have ns := aq_live w cc nc nc
  have obs := bl_data w data
  refine rc_induct ht (fun i => ∃ k, rc_count Q e o k ∧ ¬ SameRow Q k o ∧
    ∀ b, rc_count Q e o b → ¬ SameRow Q b o → Within Q e o b i →
    ∀ n x, rc_count Q e o n → ¬ SameRow Q n o →
      BLWeight Q e o G n x → BBGlobalCover Q e o s b n → BBCube Q e o k n x) ?_ ?_
  · intro i io
    refine ⟨e,count_one w,am_one_live w,?_⟩
    rintro b hb nb ⟨v,hv,bv⟩
    exact (nb (ro_proper w (roc_nonnegative w hb) (roc_nonnegative w hv)
      ((ag_rows w am_refl am_refl io).mp bv)).1).elim
  rintro i j _ ⟨k,hk,nk,prev⟩ ij
  obtain ⟨l,hl,sk⟩ := cd_mul w hs hk
  have nl := aq_live w sk ns nk
  refine ⟨l,hl,nl,?_⟩
  intro b _ nb bj n x hn
  refine row_count_descent w (fun a => ∀ v, ¬ SameRow Q a o →
    BLWeight Q e o G a v → BBGlobalCover Q e o s b a → BBCube Q e o l a v) ?_ hn x
  intro a ha ih z na az cover
  rcases hs_row_cases w a e with ae|ue
  · exact bb_global_unit w data hl nl ha na ae az
  obtain ⟨p,hp,pa⟩ := count_prime_factor w ha na ue
  obtain ⟨r,d,m,block⟩ := bx_block_exists w ha na hp pa
  obtain ⟨hd,nd,_,_,_,pd,_,lt⟩ := bx_block_info w block
  obtain ⟨_,_,pow,hm,pm,dm⟩ := block
  have nm := fun mo => pm (cd_zero w hp.1 mo)
  have ma : CountDvd Q e o m a := ⟨d,hd,aq_comm w dm (cd_axis w hm)⟩
  obtain ⟨u,du⟩ := obs.1 d hd nd
  obtain ⟨v,mv⟩ := obs.1 m hm nm
  have hu := obs.2.1 d u hd nd du
  have hv := obs.2.1 m v hm nm mv
  have uv := factor p r d m a u v z hp pow hm pm dm du mv az
  obtain ⟨y,_,cd⟩ := cd_mul w hc hd
  have box := bound p r d u y hp pow du cd
  rcases cover p hp pa with pb|sp
  · obtain ⟨g,hg,ng,gi,next⟩ := bb_global_drop w hp pm ma nb pb ij bj cover
    obtain ⟨h,_,sd⟩ := cd_mul w hs hd
    have sh := divisor_within w hs (aq_live w sd ns nd) ⟨d,hd,sd⟩
    exact bb_combine w hs hk hd hm dm uv sk (bb_square w hc hd hs cd box cc sd sh)
      (prev g hg ng gi m v hm nm mv next) hu hv
  have sd := within_trans w sp (divisor_within w hp.1 nd pd)
  have next : BBGlobalCover Q e o s b m := fun q hq qm => cover q hq (cd_trans w qm ma)
  exact bb_combine w (count_one w) hl hd hm dm uv am_one_left
    (bb_square w hc hd (count_one w) cd box cc am_one_left sd)
    (ih m hm lt v nm mv next) hu hv

/-- Cover every small prime once with a common multiple through c².
    The resulting cubic bound holds simultaneously at all inputs. -/
theorem bb_global (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (factor : BBFactors Q e o (BLWeight Q e o G))
    (hc : rc_count Q e o c) (nc : ¬ SameRow Q c o) (bound : BBLocal Q e o c G) :
    ∃ k, rc_count Q e o k ∧ ∀ n x, rc_count Q e o n → ¬ SameRow Q n o →
      BLWeight Q e o G n x → BBCube Q e o k n x := by
  obtain ⟨s,hs,cc⟩ := cd_mul w hc hc
  obtain ⟨b,hb,nb,all⟩ := count_common_multiple w hs
  obtain ⟨k,hk,_,through⟩ := bb_global_through w data factor hc nc bound cc hb
  refine ⟨k,hk,?_⟩
  intro n x hn nn read
  refine through b hb nb (bo_inside w) n x hn nn read ?_
  intro p hp _
  rcases rc_distance w hp.1 hs with ⟨d,hd,pd|sd⟩
  · exact .inl (all p hp.1 hp.2.1 ⟨d,hd,pd⟩)
  exact .inr ⟨d,hd,sd⟩

#print axioms BBGlobalCover
#print axioms bb_global_drop
#print axioms bb_global_unit
#print axioms bb_global_through
#print axioms bb_global
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
