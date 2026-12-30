import BYxModel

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

/-- Work directly with the two observed counts. This uses the
    actual loss s even when marked cells collide at the prime. -/
theorem byy_actual (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (hp : CountPrime Q e o p)
    (keep : ¬ CountDvd Q e o p h)
    (base : BARead Q e o A B p (fun _ _ => False) a b)
    (obs : BARead Q e o A B p F c d)
    (drop : IntrinsicSum Q c s a) (sum : IntrinsicSum Q s q k)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) k G)
    (ph : am_mul Q e o p h g) (right : BORepeat Q e o (BUCoeff Q e o A B g) k H)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) :
    (∃ u, BMvRead Q e o A B p k F G n u) ∧
      ∀ u v y δ, BMvRead Q e o A B p k F G n u → BOTotal Q e o H n v →
        BKAt Q e o G n p y → am_mul Q e o q y δ → IntrinsicSum Q v δ u := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have src := (bu_reading w hA hB mask).1
  obtain ⟨hk,data⟩ := bo_layer w src path
  obtain ⟨N,grid,hN,_⟩ := bu_count w hA hB hp
  obtain ⟨m,t,r,pp,scan,te⟩ := bv_first grid
  have first : BARead Q e o A B p (fun _ _ => False) t r := ⟨m,pp,scan⟩
  have ae := (ag_rows w (ba_single w first base).1 am_refl am_refl).mp te
  obtain ⟨l,ep⟩ := plus e p
  obtain ⟨b',pb,Nb⟩ := bu_prime w hp hN grid keep ep
  obtain ⟨a',pa,ha,_,out,rel⟩ := bmv_filter w hA hB mask path hp keep ph right
  have Na := (ag_rows w am_refl (src.2.2 p p b' a' hp.1 hp.2.1 am_refl pb pa) am_refl).mp Nb
  obtain ⟨l',al⟩ := plus a a'
  have le := bp_swap w ae Na al
  have aa := (ag_rows w am_refl am_refl (grp.cancel (an_swap w le) ep am_refl)).mp al
  refine ⟨(byd_supply w data hp hk obs hn nn).1,?_⟩
  rintro u v y δ ⟨_,_,j,z,x,y',t',also,ck,jz,orig,one,two,_,_,_,pz,zy,xl,uz⟩
    total atp qy
  have cj := (ag_rows w (ba_single w also obs).1 am_refl am_refl).mp ck
  have aq := defect_assoc w drop sum cj
  obtain ⟨r',qr⟩ := plus q z
  have ra := grp.cancel (az_rotate w aq qr jz) aa am_refl
  have qz := (ag_rows w am_refl am_refl ra).mp qr
  obtain ⟨_,_,_,pz',ay,xl',va⟩ := be_total w data out hp.1 hp.2.1 ha rel hn nn orig one two total
  have same := grp.single ((ag_rows w am_refl (am_congr w pz' pz am_refl am_refl)
    am_refl).mp xl') xl
  have yy := (bo_sum_data w (bo_sum_data w (bk_stride w data hp.1 hp.2.1))).2.2
    n n y y' hn nn am_refl atp one
  have dz := ad_right w grp qz (am_move w qy am_refl yy am_refl) zy ay
  obtain ⟨u',vd⟩ := plus v δ
  have vz := defect_assoc w vd dz va
  exact (ag_rows w am_refl am_refl (grp.cancel (an_swap w vz) (an_swap w uz) same)).mp vd

/-- Compare the marked reading of the original layer with the actual
    total after omitting p at that same depth. If the depth is s + q
    for s marked pairs, their difference is q copies of the original
    stride total. The exceptional set precedes all endpoints. -/
theorem byy_omit (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (list : BCuList Q e o A B s F) (sum : IntrinsicSum Q s q k) :
    BVOutside Q e o (fun p => ¬ CountDvd Q e o p h ∧
      ∀ G g H, BORepeat Q e o (BUCoeff Q e o A B h) k G → am_mul Q e o p h g →
        BORepeat Q e o (BUCoeff Q e o A B g) k H →
        ∀ n, rc_count Q e o n → ¬ SameRow Q n o →
          (∃ u, BMvRead Q e o A B p k F G n u) ∧
          ∀ u v y δ, BMvRead Q e o A B p k F G n u → BOTotal Q e o H n v →
            BKAt Q e o G n p y → am_mul Q e o q y δ → IntrinsicSum Q v δ u) := by
  have hh := ((bu_mask w hA hB).2 h mask).1
  refine bv_map (bv_join w (bv_keep hh nh) (bcu_loss w hA hB list)) ?_
  rintro p hp ⟨keep,loss⟩
  obtain ⟨N,grid,_⟩ := bu_count w hA hB hp
  obtain ⟨m,a,b,pp,scan,ae⟩ := bv_first grid
  have base : BARead Q e o A B p (fun _ _ => False) a b := ⟨m,pp,scan⟩
  obtain ⟨R,⟨l,c,d,pl,rest,ce⟩,rs⟩ := loss N grid
  have obs : BARead Q e o A B p F c d := ⟨l,pl,rest⟩
  obtain ⟨t,cs⟩ := (an_group w).reversible.toProbeSum.total c s
  have ta := (an_group w).cancel (an_swap w (bp_swap w ce rs cs)) (an_swap w ae) am_refl
  have ca := (ag_rows w am_refl am_refl ta).mp cs
  exact ⟨keep,fun _ _ _ path ph right _ hn nn =>
    byy_actual w hA hB mask hp keep base obs ca sum path ph right hn nn⟩

#print axioms byy_actual
#print axioms byy_omit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
