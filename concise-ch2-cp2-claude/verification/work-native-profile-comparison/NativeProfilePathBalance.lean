import NativeProfilePathRatio

/-! Orient the three pairs of squared lengths by the reached ratio
test. Every orientation has a directed path of length two. Its first
length must be nonzero and can be cancelled from the whole equation. -/
set_option genInjectivity false
set_option maxHeartbeats 2800000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Plus Times Conjugate Opposite)
open PencilMoves (zero_axis product_axis cancel_factor)
variable {X : Type} {Q : X → X → Prop} {e f i x y z a b c u v w j o : X}

/-- A nontrivial vanishing triple of radial values. -/
def Balance (Q : X → X → Prop) (e f a b c : X) :=
  Radial Q e a ∧ Radial Q e b ∧ Radial Q e c ∧
  (Origin Q a → Origin Q b → Origin Q c → False) ∧
  ∃ j o, Plus Q e f b c j ∧ Plus Q e f a j o ∧ Origin Q o

/-- Two reached inputs and a point witnessing a vanishing path sum. -/
def PathZero (Q : X → X → Prop) (e f i : X) :=
  ∃ u v z, PointReached Q e f i u ∧ PointReached Q e f i v ∧
    PathSum Q e f u v z ∧ Origin Q z

variable (h : Three Q e f i)
include h

theorem balance_swap (t : Balance Q e f a b c) : Balance Q e f a c b := by
  obtain ⟨ra,rb,rc,n,j,o,k,m,ho⟩ := t
  exact ⟨ra,rc,rb,fun x z y => n x y z,j,o,h.ground.2.moves.commute ho k,m,ho⟩

theorem balance_cycle (t : Balance Q e f a b c) : Balance Q e f b c a := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  obtain ⟨ra,rb,rc,n,j,o,k,m,ho⟩ := t
  obtain ⟨_,l⟩ := p.sum_exists ho rc ra
  obtain ⟨_,d⟩ := p.sum_exists ho rb l.1
  exact ⟨rb,rc,ra,fun y z x => n x y z,_,_,l,d,
    p.add_assoc r s h.no_box k l (p.commute ho m) d ▸ ho⟩

theorem step_zero (ab : RatioStep Q e f i a b) (oa : Origin Q a) : Origin Q b := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  obtain ⟨_,_,_,_,m⟩ := ab
  exact fun y hit => (p.factors_nonzero r s m (fun ob => ob y hit)).1 oa

theorem path_of_steps (t : Balance Q e f a b c)
    (ab : RatioStep Q e f i a b) (bc : RatioStep Q e f i b c) : PathZero Q e f i := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  obtain ⟨ra,_,_,nz,j,o,bcj,ajo,ho⟩ := t
  have an : ¬ Origin Q a := by
    intro oa
    have ob := step_zero h ab oa
    exact nz oa ob (step_zero h bc ob)
  obtain ⟨u,x,hu,nu,ax⟩ := ab
  obtain ⟨v,y,hv,nv,byc⟩ := bc
  have ur : Radial Q e u := by obtain ⟨_,cu,_⟩ := nu; exact cu.1
  have vr : Radial Q e v := by obtain ⟨_,cv,_⟩ := nv; exact cv.1
  obtain ⟨w,uv⟩ := p.product_exists r s ur vr
  obtain ⟨z,nw⟩ := norm_of_axis h (product_axis uv)
  have xy := norm_times h nu nv nw uv
  obtain ⟨_,az⟩ := p.product_exists r s ra (product_axis xy)
  have ac : Times Q e f a z c := (p.mul_assoc r s h.no_box ax xy byc az).symm ▸ az
  have xr : Radial Q e x := by obtain ⟨_,_,mx⟩ := nu; exact product_axis mx
  obtain ⟨k,xz⟩ := p.sum_exists ho xr (product_axis xy)
  obtain ⟨_,ak⟩ := p.product_exists r s ra xz.1
  have aj : Times Q e f a k j := p.single ho (p.left_dist r s h.no_box xz ax ac ak) bcj ▸ ak
  obtain ⟨l,ek⟩ := p.sum_exists ho (.inl rfl) xz.1
  obtain ⟨_,al⟩ := p.product_exists r s ra ek.1
  have eq := p.single ho (p.left_dist r s h.no_box ek (p.times_one r ra) aj al) ajo
  have ao : Times Q e f a o o := ⟨a,e,p.on_axis ra ho,p.on_axis (.inl rfl) ho,ra⟩
  have lo := cancel_factor (p.full_rays r s) an (eq ▸ al) ao
  exact ⟨u,v,l,hu,hv,⟨w,x,z,k,uv,nu,nw,xz,ek⟩,lo.symm ▸ ho⟩

theorem path_of_first_step (t : Balance Q e f a b c)
    (ab : RatioStep Q e f i a b)
    (bc : RatioStep Q e f i b c ∨ RatioStep Q e f i c b)
    (ac : RatioStep Q e f i a c ∨ RatioStep Q e f i c a) : PathZero Q e f i := by
  rcases bc with fwd|back
  · exact path_of_steps h t ab fwd
  rcases ac with dir|rev
  · exact path_of_steps h (balance_swap h t) dir back
  · exact path_of_steps h (balance_cycle h (balance_cycle h t)) rev ab

theorem path_of_balance (t : Balance Q e f a b c)
    (na : NormGraph Q e f x a) (nb : NormGraph Q e f y b)
    (nc : NormGraph Q e f z c) : PathZero Q e f i := by
  have bc := ratio_cases h nb nc
  have ac := ratio_cases h na nc
  rcases ratio_cases h na nb with ab|ba
  · exact path_of_first_step h t ab bc ac
  · exact path_of_first_step h (balance_swap h (balance_cycle h t)) ba ac bc

#print axioms Balance
#print axioms PathZero
#print axioms balance_swap
#print axioms balance_cycle
#print axioms step_zero
#print axioms path_of_steps
#print axioms path_of_first_step
#print axioms path_of_balance
end Concise.NativeIncidenceDiagram.LocalBook.Profile
