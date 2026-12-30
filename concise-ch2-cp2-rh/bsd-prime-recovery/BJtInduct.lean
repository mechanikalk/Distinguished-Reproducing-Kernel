import BJtStep
import BJtChoose
import BJtTest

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

/-- A bound on the entire original prefix through m gives a bound on
    the entire restricted prefix through v m at the very same depth. -/
def BJtEstimate (Q : X → X → Prop) (e o d s j v : X) (F : X → X → Prop) : Prop :=
  ∀ i G, BORepeat Q e o F i G →
    ∀ k r m, rc_count Q e o k → rc_count Q e o r → rc_count Q e o m →
      (∀ n z, rc_count Q e o n → Within Q e o n m →
        BOTotal Q e o G n z → BEBox Q e o k r n z) →
    ∀ x y a b c H n z, rpow_at Q e o s j x → rpow_at Q e o d j y →
      am_mul Q e o x k a → am_mul Q e o y r b → am_mul Q e o v m c →
      BORepeat Q e o (BFsKeep Q o (CountDvd Q e o v) F) i H →
      rc_count Q e o n → Within Q e o n c → BOTotal Q e o H n z → BEBox Q e o a b n z

theorem bjt_empty (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hd : rc_count Q e o d) (hs : rc_count Q e o s) (jo : SameRow Q j o) :
    (∀ i, rc_count Q e o i →
      (BOFades Q e o (BFsKeep Q o (CountDvd Q e o e) F) i ↔ BOFades Q e o F i)) ∧
    BJtEstimate Q e o d s j e F := by
  constructor
  · intro i hi
    obtain ⟨G,path⟩ := bo_supply (F:=F) hi
    have left := bfs_keep w data (bic_test w (count_one w))
    refine (bo_replace w left data ?_ path am_refl).trans (bo_replace w data data
      (fun m _ _ hm nm => data.2.2 m m _ _ hm nm am_refl) path am_refl).symm
    intro m a b hm nm cut fb
    exact data.2.2 m m a b hm nm am_refl
      (cut.resolve_right (fun no => no.1 ⟨m,hm,am_one_left⟩)).2 fb
  intro i G path k r m hk hr hm early x y a b c H n z sx dy xk yr em more hn nc total
  have xe := (rpow_zero_iff w (cd_axis w hs) jo).mp sx
  have ye := (rpow_zero_iff w (cd_axis w hd) jo).mp dy
  have cm := am_congr w em am_one_left am_refl am_refl
  obtain ⟨v,orig,vz⟩ := bic_unit w data path more total hn
  have nm := within_trans w nc ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr cm⟩
  obtain ⟨l,q,g,kv,sq,rq,bound⟩ := early n v hn nm orig
  exact ⟨l,q,g,am_move w kv (am_congr w am_one_left xk (am_rev xe) am_refl) vz am_refl,sq,
    am_move w rq (am_congr w am_one_left yr (am_rev ye) am_refl) am_refl am_refl,bound⟩

/-- The same least divisor works at once for every depth and every prefix. -/
theorem bjt_induct (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (hd : rc_count Q e o d) (ds : IntrinsicSum Q d e s)
    (gap : BMvGap Q e o A B h d s t)
    (prod : BIcProduct Q e o t j u) :
    ∃ v, BJtMeet Q e o (BUCoeff Q e o A B h) u v ∧
      (∀ i, rc_count Q e o i →
        (BOFades Q e o (BFsKeep Q o (CountDvd Q e o v) (BUCoeff Q e o A B h)) i ↔
          BOFades Q e o (BUCoeff Q e o A B h) i)) ∧
      BJtEstimate Q e o d s j v (BUCoeff Q e o A B h) := by
  have data := (bu_reading w hA hB mask).1
  have hs := rc_succ hd ds
  refine (prod (fun j u => rc_count Q e o j ∧ rc_count Q e o u ∧
    ∃ v, BJtMeet Q e o (BUCoeff Q e o A B h) u v ∧
      (∀ i, rc_count Q e o i →
        (BOFades Q e o (BFsKeep Q o (CountDvd Q e o v) (BUCoeff Q e o A B h)) i ↔
          BOFades Q e o (BUCoeff Q e o A B h) i)) ∧
      BJtEstimate Q e o d s j v (BUCoeff Q e o A B h))
    (fun _ jo => ⟨rc_null jo,count_one w,e,bjt_one w,bjt_empty w data hd hs jo⟩) ?_).2.2
  rintro j l u p u' ⟨hj,hu,v,meet,prev,ih⟩ jl hp pt fresh pu
  obtain ⟨a,pa⟩ := data.1 p hp.1 hp.2.1
  obtain ⟨q,z,b,c,factor,hq,nq,qv,hc,nc,unit,hb,good,⟨r,L',x,y,hr,br,rl,sx,dy,le⟩,shift⟩ :=
    bjt_choose w hA hB mask hd ds gap meet.1 hp (bjt_fresh w hu meet hp fresh) pt pa
  have next := bjt_more w data hu meet hp fresh pa factor pu qv
  have old := bfs_keep w data (bic_test w meet.1)
  have dst := bfs_keep w data (bic_test w next.1)
  obtain ⟨G,out,law⟩ := bjt_supply w old hp hb
  refine ⟨rc_succ hj jl,count_mul w hp.1 hu pu,z,next,?_,?_⟩
  · intro i hi
    exact (bsl_copy w out dst hq nq hc nc (shift G law) hi).trans
      ((bjt_test w old out hp hb law good hi).trans (prev i hi))
  intro i I path k a m hk ha hm early X' Y' A' B' C' H n Z' sx' dy' xk ya zm more hn nC total
  obtain ⟨x',sp,hx⟩ := bmo_pow w hs hj
  obtain ⟨y',dp,hy⟩ := bmo_pow w hd hj
  obtain ⟨a',ha',Xk⟩ := cd_mul w hx hk
  obtain ⟨b',hb',Ya⟩ := cd_mul w hy ha
  obtain ⟨c',hc',vm⟩ := cd_mul w meet.1 hm
  have sa := bhc_assoc w ((rpow_step w sp jl).mp sx') Xk xk
  have db := bhc_assoc w ((rpow_step w dp jl).mp dy') Ya ya
  obtain ⟨U,part⟩ := bo_supply (F:=BFsKeep Q o (CountDvd Q e o v) (BUCoeff Q e o A B h))
    (bo_layer w data path).1
  refine bjt_step w old out dst hp hb law hq nq hc unit (shift G law) hd ds hr br rl sx dy le
    ha' hb' sa db part more ?_ hn total
  intro m' z' t' hm' qm tn read
  exact ih i I path k a m hk ha hm early x' y' a' b' c' U m' z' sp dp Xk Ya vm part hm'
    (be_order w hq nq hm' hc' qm (bhc_assoc w qv vm zm) (within_trans w tn nC)) read

#print axioms BJtEstimate
#print axioms bjt_empty
#print axioms bjt_induct
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
