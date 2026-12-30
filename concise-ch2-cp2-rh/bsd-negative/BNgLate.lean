import BMvReturn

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

/-- If the loss at d n covers the absolute total at n up to the
    fixed factor s, then arbitrarily late cuts admit both comparisons
    on the same loss. The two scales are (2d)² k s and (2d)³ s. -/
theorem bng_often (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (small : BCrSmall Q e o (BSmSize Q e o F))
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o)
    (save : ∀ n m a b x c t, rc_count Q e o n → ¬ SameRow Q n o →
      am_mul Q e o d n m → BOTotal Q e o (BSmSize Q e o F) n a →
      BClLoss Q e o F m b x c → am_mul Q e o s c t → Within Q e o a t)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o)
    (peaks : BMdPeaks Q e o F k) :
    ∃ u v, rc_count Q e o u ∧ ¬ SameRow Q u o ∧ rc_count Q e o v ∧
      ¬ SameRow Q v o ∧ BClOften Q e o F u v := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨p,two⟩ := plus e e
  have hp := rc_succ (count_one w) two
  have np := ri_two_live w two
  obtain ⟨l,hl,td⟩ := cd_mul w hp hd
  have nl := aq_live w td np nd
  have pl := divisor_within w hp nl ⟨d,hd,td⟩
  obtain ⟨q,hq,dd⟩ := cd_mul w hl hl
  have nq := aq_live w dd nl nl
  obtain ⟨K',hK,qk⟩ := cd_mul w hq hk
  obtain ⟨L',hL,dq⟩ := cd_mul w hl hq
  obtain ⟨U',hU,Ks⟩ := cd_mul w hK hs
  obtain ⟨V',hV,Ls⟩ := cd_mul w hL hs
  have mag := bmag_size_data w data
  have pos : ∀ i a, rc_count Q e o i → ¬ SameRow Q i o →
      BSmSize Q e o F i a → rc_count Q e o a := fun _ _ _ _ hit => hit.1
  refine ⟨U',V',hU,aq_live w Ks (aq_live w qk nq nk) ns,hV,
    aq_live w Ls (aq_live w dq nl nq) ns,?_⟩
  intro b hb
  obtain ⟨a,u,v,ha,na,ba,first,ku,av⟩ := peaks b hb
  obtain ⟨n,m,x,y,z,t,hn,nn,bn,dn,left,last,kx,nz,qx,yt⟩ :=
    bcl_stop w mag pos small hk nk hl two pl dd ha na ba first ku av
  have hm := count_mul w hl hn dn
  have nm := aq_live w dn nl nn
  have bm := within_trans w bn (divisor_within w hn nm ⟨l,hl,aq_comm w dn (cd_axis w hn)⟩)
  obtain ⟨i,add⟩ := plus n n
  have hi := count_add w hn hn add
  have pi' := (ri_double w two).mpr add
  have di := bhc_assoc w (aq_comm w td (cd_axis w hd)) pi' dn
  obtain ⟨j,cost⟩ := bo_exists w (bo_sum_data w mag) (rc_null am_refl) hi
  obtain ⟨g,h,c,loss⟩ := bcl_exact w data hm nm
  obtain ⟨r,hr,sc⟩ := cd_mul w hs loss.2.2.1
  have jr := save i m j g h c r hi (aq_live w pi' np nn) di cost loss sc
  have hx := (biv_seen w left (fun _ _ _ _ _ hit => hit.1)).1
  have hy := (biv_seen w last (fun _ _ _ _ _ hit => hit.1)).1
  obtain ⟨a₁,_,nx⟩ := cd_mul w hn hx
  obtain ⟨b₁,_,my⟩ := cd_mul w hm hy
  have ar := within_trans w (bcl_floor w mag pos hn add left cost nx) jr
  have gb := bcl_ceiling w mag pos hm last loss.1 my
  obtain ⟨r₁,_,sq⟩ := cd_mul w hm hm
  obtain ⟨u₁,_,Kr⟩ := cd_mul w hK hr
  obtain ⟨v₁,_,Lr⟩ := cd_mul w hL hr
  exact ⟨m,g,h,c,r₁,u₁,v₁,hm,nm,bm,loss,sq,am_compose w Ks sc Kr,am_compose w Ls sc Lr,
    bcl_bounds w hn hl hk hx dd qk dq dn kx nz qx yt nx ar my gb sq Kr Lr⟩

#print axioms bng_often
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
