import AbcSmoothEntry
import AbcSmoothTwo

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d n p r : X}

def AbcSmoothNeighbors (Q : X → X → Prop) (e o d p c : X) : Prop :=
  ∃ x y, AbcSmooth Q e o d x ∧ AbcSmooth Q e o p y ∧
    ((IntrinsicSum Q x e y ∧ SameRow Q c y) ∨ (IntrinsicSum Q e y x ∧ SameRow Q c x))

theorem abc_smooth_single_hit (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (sa : AbcSmooth Q e o p a) (ne : ¬ SameRow Q a e) :
    CountDvd Q e o p a := by
  obtain ⟨q,hq,qa⟩ := count_prime_factor w sa.1 sa.2.1 ne
  exact cd_move w qa (am_rev (abc_prime_equal w hp hq (sa.2.2 q hq qa))) am_refl

/-- If a single prime supports both summands, coprimality makes one
    of them a unit. The other is the predecessor of the height. -/
theorem abc_smooth_single_sum (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (sa : AbcSmooth Q e o p a) (sb : AbcSmooth Q e o p b)
    (cop : CountCoprime Q e o a b) (sum : IntrinsicSum Q a b c) :
    (SameRow Q a e ∨ SameRow Q b e) ∧
      ∃ x, AbcSmooth Q e o p x ∧ IntrinsicSum Q e x c ∧ CountCoprime Q e o x c := by
  obtain ⟨ac,bc⟩ := abc_support_coprime w sa.1 sb.1 sum cop
  rcases hs_row_cases w a e with ae|na
  · exact ⟨.inl ae,b,sb,(ag_rows w ae am_refl am_refl).mp sum,bc⟩
  have be := (hs_row_cases w b e).resolve_right fun nb =>
    hp.2.2.1 (cop p hp.1 (abc_smooth_single_hit w hp sa na) (abc_smooth_single_hit w hp sb nb))
  exact ⟨.inr be,a,sa,(ag_rows w be am_refl am_refl).mp (an_swap w sum),ac⟩

/-- Two divides exactly one of the three terms. The other two are
    supported on p. If the height has both primes, both summands
    equal the unit and the height is two. -/
theorem abc_smooth_split_data (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r) (two : IntrinsicSum Q e e d)
    (hp : CountPrime Q e o p)
    (cover : ∀ q, CountPrime Q e o q → CountDvd Q e o q n →
      CountDvd Q e o q d ∨ CountDvd Q e o q p) :
    (SameRow Q a e ∨ SameRow Q b e) ∧ AbcSmoothNeighbors Q e o d p c := by
  have hd := abc_leg_two_prime w two
  have dn := abc_two_hits w point two
  obtain ⟨hc,nc,_⟩ := abc_positive w point
  obtain ⟨ha,hb,na,nb,cop,sum,⟨t,ab,tc⟩,_⟩ := point
  obtain ⟨ac,bc⟩ := abc_support_coprime w ha hb sum cop
  have tn : CountDvd Q e o t n := ⟨c,hc,tc⟩
  have an' := cd_trans w (show CountDvd Q e o a t from ⟨b,hb,ab⟩) tn
  have bn := cd_trans w (show CountDvd Q e o b t from ⟨a,ha,aq_comm w ab (cd_axis w hb)⟩) tn
  have cn : CountDvd Q e o c n := ⟨t,count_mul w ha hb ab,aq_comm w tc (cd_axis w hc)⟩
  have onP {x : X} (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
      (xn : CountDvd Q e o x n) (miss : ¬ CountDvd Q e o d x) : AbcSmooth Q e o p x := by
    refine ⟨hx,nx,?_⟩
    intro q hq qx
    exact (cover q hq (cd_trans w qx xn)).resolve_left fun qd =>
      miss (cd_move w qx (am_rev (abc_prime_equal w hd hq qd)) am_refl)
  have onD {x : X} (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
      (xn : CountDvd Q e o x n) (miss : ¬ CountDvd Q e o p x) : AbcSmooth Q e o d x := by
    refine ⟨hx,nx,?_⟩
    intro q hq qx
    exact (cover q hq (cd_trans w qx xn)).resolve_right fun qp =>
      miss (cd_move w qx (am_rev (abc_prime_equal w hp hq qp)) am_refl)
  have casesD : CountDvd Q e o d c ∨ ¬ CountDvd Q e o d c := by
    rcases (abc_support_product w ha hb hc ab tc hd).mp dn with da|db|dc
    · exact .inr fun dc => hd.2.2.1 (ac d hd.1 da dc)
    · exact .inr fun dc => hd.2.2.1 (bc d hd.1 db dc)
    exact .inl dc
  rcases casesD with dc|miss
  · have sa := onP ha na an' (fun da => hd.2.2.1 (ac d hd.1 da dc))
    have sb := onP hb nb bn (fun db => hd.2.2.1 (bc d hd.1 db dc))
    obtain ⟨unit,x,sx,ex,xc⟩ := abc_smooth_single_sum w hp sa sb cop sum
    have sc : AbcSmooth Q e o d c := by
      rcases cd_decide w hp.1 hc with pc|notp
      · have xe := (hs_row_cases w x e).resolve_right fun ne =>
          hp.2.2.1 (xc p hp.1 (abc_smooth_single_hit w hp sx ne) pc)
        have cd := (an_group w).single ((ag_rows w am_refl xe am_refl).mp ex) two
        exact ⟨hc,nc,fun _ _ qc => cd_move w qc am_refl cd⟩
      exact onD hc nc cn notp
    exact ⟨unit,c,x,sc,sx,.inr ⟨ex,am_refl⟩⟩
  have sc := onP hc nc cn miss
  have ne : ¬ SameRow Q c e := by
    intro ce
    obtain ⟨i,hi,ie⟩ := (rc_cases ha).resolve_left na
    have ca : Within Q e o c a :=
      ⟨i,hi,(ag_rows w (am_rev ce) am_refl am_refl).mp (an_swap w ie)⟩
    exact read_no_back w (show Smaller Q e o a c from ⟨b,hb,nb,sum⟩) ca
  have pc := abc_smooth_single_hit w hp sc ne
  have sa := onD ha na an' (fun pa => hp.2.2.1 (ac p hp.1 pa pc))
  have sb := onD hb nb bn (fun pb => hp.2.2.1 (bc p hp.1 pb pc))
  obtain ⟨unit,x,sx,ex,_⟩ := abc_smooth_single_sum w hd sa sb cop sum
  exact ⟨unit,x,c,sx,sc,.inl ⟨an_swap w ex,am_refl⟩⟩

theorem abc_smooth_split (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r) (two : IntrinsicSum Q e e d)
    (hp : CountPrime Q e o p)
    (cover : ∀ q, CountPrime Q e o q → CountDvd Q e o q n →
      CountDvd Q e o q d ∨ CountDvd Q e o q p) : AbcSmoothNeighbors Q e o d p c :=
  (abc_smooth_split_data w point two hp cover).2

#print axioms AbcSmoothNeighbors
#print axioms abc_smooth_single_hit
#print axioms abc_smooth_single_sum
#print axioms abc_smooth_split_data
#print axioms abc_smooth_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
