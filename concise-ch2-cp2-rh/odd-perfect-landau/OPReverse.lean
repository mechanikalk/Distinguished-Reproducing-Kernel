import OPChains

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

/-- Compare with any target prefix covering the preimages reached so far.
    At a hit, every earlier product has its preimage strictly before the
    current one, so the shorter prefix suffices for the earlier sum. -/
theorem op_reverse (w : rw_marked Q e o f M D P) {T U : X → Prop}
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o)
    (back : ∀ x, rc_count Q e o x → T x →
      ∃ y, rc_count Q e o y ∧ am_mul Q e o p y x ∧ Within Q e o y m ∧
        ∀ y', SameRow Q y y' → U y')
    (src : CountRead Q e o T n c s) (tgt : CountRead Q e o U m j u)
    (pu : am_mul Q e o p u r) : Within Q e o s r := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  refine src (fun a _ v => ∀ b k t h, CountRead Q e o U b k t →
    (∀ l z, rc_count Q e o l → am_mul Q e o p l z → Within Q e o z a →
      Within Q e o l m → Within Q e o l b) →
    am_mul Q e o p t h → Within Q e o v h) ?_ ?_ m j u r tgt
      (fun _ _ _ _ _ lm => lm) pu
  · intro _ _ v _ _ vo b k t h read _ pt
    exact ⟨h,count_mul w hp (count_read_counts w read).2.2 pt,
      (ag_rows w (am_rev vo) am_refl am_refl).mp (zero h).1⟩
  intro a x _ v _ q ha ih ax step b k t h read cover pt
  rcases step with ⟨tx,_,vx⟩|⟨_,_,vq⟩
  · obtain ⟨y,hy,py,ym,hit⟩ := back x (rc_succ ha ax) tx
    have yb := cover y x hy py ⟨o,rc_null am_refl,(zero x).2⟩ ym
    have ny : ¬ SameRow Q y o := fun yo => roc_live w ha ax ((am_zero w py).mpr (.inr yo))
    obtain ⟨d,j',u',v',old,dy,uy,vt⟩ := op_before w read hy ny hit yb
    obtain ⟨i,_,pj⟩ := cd_mul w hp (count_read_counts w old).2.2
    have vi : Within Q e o v i := by
      refine ih d j' u' i old ?_ pj
      intro l z hl pl za _
      rcases op_bound w hl hy with ly|⟨g,hg,ng,yg⟩
      · rcases odd_upper w dy ly with ld|same
        · exact ld
        have zx := am_congr w pl py am_refl same
        obtain ⟨g,hg,zg⟩ := za
        exact (read_no_back w ⟨e,count_one w,am_one_live w,ax⟩
          ⟨g,hg,(ag_rows w zx am_refl am_refl).mp zg⟩).elim
      obtain ⟨f',hf',pg⟩ := cd_mul w hp hg
      have nf : ¬ SameRow Q f' o := fun fo => ((am_zero w pg).mp fo).elim np ng
      exact (read_no_back w ⟨f',hf',nf,ag_distrib w yg py pg pl⟩
        (within_trans w za ⟨e,count_one w,ax⟩)).elim
    obtain ⟨l,pv,_⟩ := am_total w (cd_axis w hp) v'
    have ql := (op_shift w (an_swap w vx) (an_swap w (ag_distrib w uy pj py pv))).mpr vi
    obtain ⟨g,hg,vg⟩ := vt
    obtain ⟨z,hz,pg⟩ := cd_mul w hp hg
    exact within_trans w ql ⟨z,hz,ag_distrib w vg pv pg pt⟩
  obtain ⟨g,hg,vg⟩ := ih b k t h read (fun l z hl pl za =>
    cover l z hl pl (within_trans w za ⟨e,count_one w,ax⟩)) pt
  exact ⟨g,hg,(ag_rows w vq am_refl am_refl).mp vg⟩

#print axioms op_reverse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
