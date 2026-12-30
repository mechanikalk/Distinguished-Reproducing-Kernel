import BMdPrime
import BMdAlgebra
import BMdOnes
import BMdSlice
import BMdBase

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

/-- Restore a prime. Both smaller readings keep the same removed
    primes and the same clearing. The two comparisons with bound p
    together pay for one comparison with the preceding bound j. -/
theorem bmd_step (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (ii : am_mul Q e o i i J) (jd : IntrinsicSum Q J e d) (dl : IntrinsicSum Q d d l)
    (hj : rc_count Q e o j) (lj : Within Q e o l j) (jp : IntrinsicSum Q j e p)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hp : CountPrime Q e o p) (pt : am_mul Q e o p t g) (miss : ¬ CountDvd Q e o p t)
    (keep : ¬ CountDvd Q e o p h) (hx : rc_count Q e o x)
    (next : ∀ y, rc_count Q e o y → Within Q e o y x → BMdAt Q e o G p l g y) :
    BMdAt Q e o G j l t x := by
  intro m r u v s xx hr all src dst jl
  obtain ⟨hi,data⟩ := bo_layer w (bu_reading w hA hB mask).1 path
  have fac := bsp_factor w hA hB ((bu_mask w hA hB).2 h mask).1 path
  have hJ := count_mul w hi hi ii
  have hd := rc_succ hJ jd
  have hl := count_add w hd hd dl
  have hg := count_mul w hp.1 ht pt
  have ng := aq_live w pt hp.2.1 nt
  have hm := count_mul w hx hx xx
  have out := bnp_part w (bsp_rough_data w (bmag_size_data w data) hg ng) hr
  obtain ⟨u',src'⟩ := bo_exists w (bnp_part w (bsp_rough_data w (ba_ones w) hg ng) hr)
    (rc_null am_refl) hx
  obtain ⟨v',dst'⟩ := bo_exists w out (rc_null am_refl) hm
  have cover : BACovers Q e o x r := fun _ ha na ax =>
    all _ ha na (within_trans w ax (count_square_bound w hx xx))
  obtain ⟨y,b,b',a,r₁,r₂,r₃,r₄,r₅,hy,py,ax,yx,old,new,bu,lower,
      pu',pu,sub,pb,pb',sum,upper⟩ := bmd_ones w ht nt hp pt miss hr hx cover src src'
  obtain ⟨n,hn,yy⟩ := cd_mul w hy hy
  obtain ⟨z,small⟩ := bo_exists w out (rc_null am_refl) hn
  obtain ⟨q,_,pp⟩ := cd_mul w hp.1 hp.1
  obtain ⟨c,hc,Jc⟩ := within_trans w (show Within Q e o J l from
    within_trans w ⟨e,count_one w,jd⟩ ⟨d,hd,dl⟩) (within_trans w lj ⟨e,count_one w,jp⟩)
  have ch := an_swap w Jc
  obtain ⟨k,f',w',h',g',pow,pf,fq,hit,cf,qw,le⟩ :=
    bmd_prime w hA hB mask path hp keep pp ii hc ch
  obtain ⟨N,_,aa⟩ := cd_mul w (count_mul w hp.1 hy py) (count_mul w hp.1 hy py)
  have qn := aq_quad w py py pp yy aa
  obtain ⟨I',J',R',S',qv',cz,loss,qv,ok⟩ :=
    bmd_slice w data fac ht nt hp pt miss hr hm hn all pp qn
      (be_both w (count_mul w hp.1 hy py) hx ax aa xx) hc pow pf fq hit cf qw le dst dst' small
  obtain ⟨a',pl⟩ := (an_group w).reversible.toProbeSum.total p l
  have su := next x hx (bo_inside w) m r u' v' a' xx hr all src' dst' pl
  have smaller : BACovers Q e o n r := fun _ ha na an' =>
    all _ ha na (within_trans w an' (be_both w hy hx yx yy xx))
  have sy := next y hy yx n r b' z a' yy hr smaller new small pl
  have hu := (biv_seen w src (fun _ _ _ _ _ => bnp_count w)).1
  have hv := (biv_seen w dst (fun _ _ _ _ _ => bnp_count w)).1
  obtain ⟨a₁,_,ju⟩ := cd_mul w hj hu
  obtain ⟨b₁,_,sv⟩ := cd_mul w (count_add w hj hl jl) hv
  exact ⟨a₁,b₁,ju,sv,bmd_algebra w hj jp hJ jd dl lj hc ch pp hu
    (biv_seen w src' (fun _ _ _ _ _ => bnp_count w)).1
    (biv_seen w new (fun _ _ _ _ _ => bnp_count w)).1 hv
    (biv_seen w dst' (fun _ _ _ _ _ => bnp_count w)).1
    (biv_seen w small (fun _ _ _ _ _ => bnp_count w)).1 bu lower
    ⟨r₂,r₁,pu,pu',sub⟩ ⟨r₃,r₄,r₅,pb,pb',sum,upper⟩
    ⟨S',I',J',R',qv,qv',cz,loss,ok⟩ pl su sy jl ju sv⟩

#print axioms bmd_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
