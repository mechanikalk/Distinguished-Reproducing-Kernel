import HNRead

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f p : X}
variable {γ : Type} {Λ : γ → Prop} {δ : γ → γ}
variable {L₀ L₁ : (γ → X → Prop) → (γ → X → Prop) → (γ → X → Prop) → (γ → X → Prop) → Prop}

/-- The forward and reverse equations at the same edge respect
    addition, scalar weights and advancement of the tests. -/
theorem hn_move_law (w : rw_marked Q e o f M D P) (step : ∀ j, Λ j → Λ (δ j))
    (rp : Aligned Q e p) : HNLaw Q e o δ (HNMove Q e o Λ δ p) := by
  refine ⟨?_,?_,?_,?_⟩
  · have blank : HNHas Λ (fun _ x => x = o) := fun _ _ => ⟨o,rfl⟩
    refine ⟨blank,blank,blank,blank,?_⟩
    intro l hl u h y j x hu hh hy hj hx
    subst u h y j x
    obtain ⟨r,rr,pr,_⟩ := am_star_total w rp
    have zero := ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1
    exact ⟨r,o,o,pr,am_zero_right w rp,zero,am_zero_right w rr,zero⟩
  · rintro U H Y J V G Z L ⟨u₀,h₀,y₀,j₀,one⟩ ⟨v₀,g₀,z₀,l₀,two⟩
    refine ⟨hn_plus w u₀ v₀,hn_plus w h₀ g₀,hn_plus w y₀ z₀,hn_plus w j₀ l₀,?_⟩
    rintro i hi u h y j x ⟨u₁,u₂,uu,vu,su⟩ ⟨h₁,h₂,hh,gh,sh⟩
      ⟨y₁,y₂,yy,zy,sy⟩ ⟨j₁,j₂,jj,lj,sj⟩ ⟨x₁,x₂,ux,vx,sx⟩
    obtain ⟨r,t₁,v₁,pr,pj₁,tx₁,ru₁,vj₁⟩ := one i hi _ _ _ _ _ uu hh yy jj ux
    obtain ⟨s,t₂,v₂,ps,pj₂,tx₂,su₂,vj₂⟩ := two i hi _ _ _ _ _ vu gh zy lj vx
    obtain ⟨t,pj,_⟩ := am_total w rp j
    obtain ⟨v,ru,_⟩ := am_total w (ad_axis w ru₁) u
    have ru₂ := am_move w su₂ (am_star_congr w ps pr am_refl) am_refl am_refl
    exact ⟨r,t,v,pr,pj,raq_medial w tx₁ tx₂ (ag_distrib w sj pj₁ pj₂ pj) sx sh,
      ru,raq_medial w vj₁ vj₂ (ag_distrib w su ru₁ ru₂ ru) sj sy⟩
  · rintro a U H Y J ra ⟨u₀,h₀,y₀,j₀,one⟩
    refine ⟨hn_times w ra u₀,hn_times w ra h₀,hn_times w ra y₀,hn_times w ra j₀,?_⟩
    rintro i hi u h y j x ⟨u₁,uu,au⟩ ⟨h₁,hh,ah⟩ ⟨y₁,yy,ay⟩ ⟨j₁,jj,aj⟩ ⟨x₁,ux,ax⟩
    obtain ⟨r,t,v,pr,pj,tx,ru,vj⟩ := one i hi _ _ _ _ _ uu hh yy jj ux
    obtain ⟨b,at',_⟩ := am_total w ra t
    obtain ⟨c,av,_⟩ := am_total w ra v
    exact ⟨r,b,c,pr,packet_commute w aj pj at',ag_distrib w tx at' ax ah,
      packet_commute w au ru av,ag_distrib w vj av aj ay⟩
  rintro U H Y J ⟨u₀,h₀,y₀,j₀,one⟩
  exact ⟨hn_next step u₀,hn_next step h₀,hn_next step y₀,hn_next step j₀,
    fun i hi => one (δ i) (step i hi)⟩

/-- Apply each operation to the common pair at the join. -/
theorem hn_then_law (one : HNLaw Q e o δ L₀) (two : HNLaw Q e o δ L₁) :
    HNLaw Q e o δ (HNThen L₀ L₁) := by
  refine ⟨⟨_,_,one.1,two.1⟩,?_,?_,?_⟩
  · rintro U H Y J V G Z L ⟨A,B,ua,ay⟩ ⟨C,E,vc,cz⟩
    exact ⟨HNPlus Q A C,HNPlus Q B E,one.2.1 _ _ _ _ _ _ _ _ ua vc,
      two.2.1 _ _ _ _ _ _ _ _ ay cz⟩
  · rintro a U H Y J ra ⟨A,B,ua,ay⟩
    exact ⟨HNTimes Q e o a A,HNTimes Q e o a B,one.2.2.1 _ _ _ _ _ ra ua,
      two.2.2.1 _ _ _ _ _ ra ay⟩
  rintro U H Y J ⟨A,B,ua,ay⟩
  exact ⟨HNNext δ A,HNNext δ B,one.2.2.2 _ _ _ _ ua,two.2.2.2 _ _ _ _ ay⟩

/-- A run with both positions blank remains so under all four operations.
    Its initial discrepancy may be compared with any equivalent reading. -/
theorem hn_end_closed (w : rw_marked Q e o f M D P) (step : ∀ j, Λ j → Λ (δ j))
    (law : HNLaw Q e o δ L₀) : HNClosed Q e o Λ δ (HNEnd Q o Λ L₀) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro U uo
    have blank : HNZero Q o Λ (fun _ x => x = o) := by
      rintro i hi x rfl
      exact am_refl
    refine ⟨_,_,_,_,law.1,blank,blank,?_⟩
    intro i hi a b ha hb
    exact am_trans (blank i hi a ha) (am_rev (uo i hi b hb))
  · rintro U V Y ⟨A,B,C,E,first,ao,co,bu⟩ ⟨G,H,J,K,second,go,jo,hv⟩ hasU hasV add
    have blank : ∀ S T, HNZero Q o Λ S → HNZero Q o Λ T → HNZero Q o Λ (HNPlus Q S T) := by
      rintro S T so to' i hi c ⟨a,b,sa,tb,ab⟩
      exact am_trans (am_rev ((rc_add_zero w (to' i hi b tb)).mp ab)) (so i hi a sa)
    refine ⟨_,_,_,_,law.2.1 _ _ _ _ _ _ _ _ first second,blank _ _ ao go,blank _ _ co jo,?_⟩
    rintro i hi a b ⟨c,d,bc,hd,cd⟩ yb
    obtain ⟨x,ux⟩ := hasU i hi
    obtain ⟨y,vy⟩ := hasV i hi
    exact (an_group w).single
      ((ag_rows w (bu i hi c x bc ux) (hv i hi d y hd vy) am_refl).mp cd)
      (add i hi x y b ux vy yb)
  · rintro a U V ra ⟨A,B,C,E,first,ao,co,bu⟩ hasU mul
    have blank : ∀ S, HNZero Q o Λ S → HNZero Q o Λ (HNTimes Q e o a S) := by
      rintro S so i hi b ⟨x,sx,ax⟩
      exact (am_zero w ax).mpr (.inr (so i hi x sx))
    refine ⟨_,_,_,_,law.2.2.1 _ _ _ _ _ ra first,blank _ ao,blank _ co,?_⟩
    rintro i hi b c ⟨x,bx,ax⟩ vc
    obtain ⟨y,uy⟩ := hasU i hi
    exact am_congr w ax (mul i hi y c uy vc) am_refl (bu i hi x y bx uy)
  rintro U ⟨A,B,C,E,first,ao,co,bu⟩
  exact ⟨_,_,_,_,law.2.2.2 _ _ _ _ first,fun i hi => ao _ (step i hi),
    fun i hi => co _ (step i hi),fun i hi => bu _ (step i hi)⟩

#print axioms hn_move_law
#print axioms hn_then_law
#print axioms hn_end_closed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
