import BSrMatch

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

/-- Within one free extension of C, produce arbitrary nested positive
    losses, with all positions at the same prescribed poles. None can
    be a further extension over the resulting span. -/
theorem bsr_single (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (old : BUClosed Q e o A B C) (pt : BULive Q e o A B z) (free : BUFree Q e o A B C z)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
    (hy : rc_count Q e o y) (ny : ¬ SameRow Q y o) (le : Within Q e o y x) :
    ∃ s r T U, BCuList Q e o A B s T ∧ BCuList Q e o A B r U ∧
      (∀ u v, U u v → T u v) ∧ BSrGrid Q e o A B T U x y ∧
      ∀ u v, T u v → BSrPoles Q e o A B t u ∧ BUSpan Q e o A B C z u ∧
        BUFree Q e o A B C u ∧ ¬ BUFree Q e o A B (BUSpan Q e o A B C z) u := by
  have poles : BUClosed Q e o A B (BSrPoles Q e o A B t) := bsr_poles w hA hB
  have supply : ∀ u, BULive Q e o A B u → BUFree Q e o A B C u →
      ∃ a, BSrPoles Q e o A B t a ∧ BUSpan Q e o A B C u a ∧ BUFree Q e o A B C a := by
    intro u live fresh
    obtain ⟨a,ha,all,ua,fa⟩ := bsim_meet w hA hB mask nh old ht nt u live fresh
    exact ⟨a,⟨ha,all⟩,ua,fa⟩
  obtain ⟨k,hk,kx⟩ := (rc_cases hx).resolve_left nx
  obtain ⟨l,hl,ly⟩ := (rc_cases hy).resolve_left ny
  have start : BCuList Q e o A B o (fun _ _ => False) := bcu_empty am_refl
  have one : IntrinsicSum Q o e e := an_swap w ((rc_add_zero w am_refl).mpr am_refl)
  obtain ⟨I,T,s,reps,order,big,sx,base,inc,blocks,_,copies⟩ :=
    bsr_grow w hA hB mask nh old poles supply start (fun _ _ no => no.elim)
      pt free hk kx one (am_one_right w (cd_axis w hx))
  obtain ⟨U,r,small,ry,_,sub,_⟩ := bsr_nest w hA hB mask nh old start (fun _ _ no => no.elim)
    (fun _ _ no => no) big base reps order blocks copies hl (be_skip w ly kx le) ly one
    (am_one_right w (cd_axis w hy))
  refine ⟨s,r,T,U,big,small,sub,bsr_grid w hA hB big small sx ry,?_⟩
  intro u v hit
  obtain ⟨zu,pole⟩ := inc u v hit
  obtain ⟨a,b,ab,_,ua⟩ := (blocks.2 u v hit).resolve_left (fun no => no)
  have miss : ¬ C u := fun cu => (blocks.1 a b ab).2.1 (ua C old (fun _ yes => yes) cu)
  exact ⟨pole,zu,bu_replace free zu miss,fun next => next.1 zu⟩

/-- One fixed free direction can realize the two numerical losses
    and the actual supported signed rate of every positive pass. -/
theorem bsr_flat (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (scan : BOScan Q e o (BSpRough Q e o t (BAOnes Q e)) o t m)
    (lt : Smaller Q e o m t)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o)
    (hb : rc_count Q e o b) (nb : ¬ SameRow Q b o)
    (rate : BGeRead Q e o (BFsInside Q e o t) (BUCoeff Q e o A B h) a b)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) l G) (lj : IntrinsicSum Q l e j) :
    ∀ C z, BUClosed Q e o A B C → BULive Q e o A B z → BUFree Q e o A B C z →
      ∃ s r T U x y v u p q, BCuList Q e o A B s T ∧ BCuList Q e o A B r U ∧
        (∀ d g, U d g → T d g) ∧ BSrGrid Q e o A B T U x y ∧
        (∀ d g, T d g → BSrPoles Q e o A B t d ∧ BUSpan Q e o A B C z d ∧
          BUFree Q e o A B C d ∧ ¬ BUFree Q e o A B (BUSpan Q e o A B C z) d) ∧
        rpow_at Q e o t j x ∧ rpow_at Q e o m j y ∧
        am_mul Q e o x a v ∧ am_mul Q e o y b u ∧ am_mul Q e o m v p ∧ am_mul Q e o t u q ∧
        BGeRead Q e o (BFsInside Q e o t) G p q := by
  intro C z old pt free
  have hj := rc_succ (bo_layer w (bu_reading w hA hB mask).1 path).1 lj
  obtain ⟨hm,nm⟩ := bge_scan w ht nt scan
  obtain ⟨x,tx,hx⟩ := bmo_pow w ht hj
  obtain ⟨y,my,hy⟩ := bmo_pow w hm hj
  have le : Within Q e o y x := by
    obtain ⟨d,hd,_,md⟩ := lt
    exact bmo_mono w hm ht ⟨d,hd,md⟩ my tx
  obtain ⟨s,r,T,U,big,small,sub,grid,test⟩ :=
    bsr_single w hA hB mask nh ht nt old pt free hx (bmo_live w nt tx) hy (bmo_live w nm my) le
  obtain ⟨v,hv,xa⟩ := cd_mul w hx ha
  obtain ⟨u,hu,yb⟩ := cd_mul w hy hb
  obtain ⟨p,_,mv⟩ := cd_mul w hm hv
  obtain ⟨q,_,tu⟩ := cd_mul w ht hu
  obtain ⟨c,pc⟩ := (an_group w).reversible.onto p o
  exact ⟨s,r,T,U,x,y,v,u,p,q,big,small,sub,grid,test,tx,my,xa,yb,mv,tu,
    (bsr_joint w hA hB mask ht nt scan lt ha na hb nb rate tx my xa yb mv tu pc path lj).1.mpr am_refl⟩

#print axioms bsr_single
#print axioms bsr_flat
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
