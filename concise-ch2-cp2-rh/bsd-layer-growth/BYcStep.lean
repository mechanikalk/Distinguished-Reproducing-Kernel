import BYcPass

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

/-- Repeated prime factors give no additional gain. At a fresh
    prime the two factors are p+1+i and p-i, fixed by the same i. -/
theorem byc_step (w : rw_marked Q e o f M D P) {R₀ : Prop}
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (hi : rc_count Q e o i)
    (hN : rc_count Q e o N) (hl : rc_count Q e o l) (cover : BACovers Q e o N l)
    (hk : rc_count Q e o k) (hz : Aligned Q e z)
    (ht : rc_count Q e o t) (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (old : BYcPass Q e o A B h i t l b N z k v x y R₀)
    (hp : CountPrime Q e o p) (prod : am_mul Q e o p t s)
    (hd : rc_count Q e o d)
    (rule : (SameRow Q d p ∧ SameRow Q r p) ∨
      (¬ CountDvd Q e o p t ∧ ¬ CountDvd Q e o p h ∧ IntrinsicSum Q d i p ∧
        ∃ q u, IntrinsicSum Q p e q ∧ IntrinsicSum Q q i r ∧
          BUCoeff Q e o A B h p u ∧ IntrinsicSum Q u i o))
    (rx : am_mul Q e o r x α) (dy : am_mul Q e o d y β) :
    BYcPass Q e o A B h i s l b N z k v α β R₀ := by
  obtain ⟨g,H,a,hg,ng,path,keep,scan,up,rate⟩ := old
  have ts : CountDvd Q e o t s := ⟨p,hp.1,aq_comm w prod (cd_axis w ht)⟩
  obtain ⟨c,hc,tt⟩ := cd_mul w ht ht
  obtain ⟨j,tz,_⟩ := am_total w (cd_axis w ht) z
  obtain ⟨u,hu,xk⟩ := cd_mul w hx hk
  obtain ⟨m,_,pp⟩ := cd_mul w hp.1 hp.1
  have earlier := rate c j u tt tz xk
  have lower := fun {c : X} => byc_pass_upper (c:=c) w hp.1 hy (byc_pos w scan) ht prod dy up
  rcases rule with ⟨dp,rp⟩|⟨pt,ph,di,q,f₀,pe,qi,fp,neg⟩
  · refine ⟨g,H,a,hg,ng,path,fun q hq qs => keep q hq (fun qt => qs (cd_trans w qt ts)),
      scan,lower (c:=a) ?_,?_⟩
    · intro u v da pa
      exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_congr w da pa dp am_refl)⟩
    intro δ η θ ss sz αk
    exact byc_repeat w hp.1 hp.2.1 hc (am_closed w tz hz) pp (aq_quad w prod prod pp tt ss)
      (bhc_assoc w prod tz sz) (bhc_assoc w (am_move w rx rp am_refl am_refl) xk αk) earlier
  obtain ⟨pg,retain⟩ := keep p hp pt ph
  obtain ⟨g',hg',pg'⟩ := cd_mul w hp.1 hg
  obtain ⟨H',next⟩ := bo_supply (F:=BUCoeff Q e o A B g') hi
  have data := (bo_layer w (bu_data w (bu_law w hA hB hg')) next).2
  obtain ⟨a',read⟩ := byc_read w (bmag_size_data w data) hN hl cover
  refine ⟨g',H',a',hg',aq_live w pg' hp.2.1 ng,next,?_,read,
    lower (c:=a') (fun _ _ => byc_upper w hA hB mask nh hg ng hp pg ph pg' path next hi hd di
      hN hl cover scan read),?_⟩
  · intro j hj js jh
    obtain ⟨jg,stay⟩ := keep j hj (fun jt => js (cd_trans w jt ts)) jh
    have jp : ¬ CountDvd Q e o j p := fun div => js (cd_trans w div ⟨t,ht,prod⟩)
    have pj : ¬ CountDvd Q e o p j := fun div =>
      js (cd_move w ⟨t,ht,prod⟩ (bhc_prime w hp hj div) am_refl)
    exact ⟨fun div => jg ((count_euclid w hj hp.1 hg pg' div).resolve_left jp),
      fun u hit => be_keep w hA hB hg hp pg' pj (stay u hit)⟩
  intro δ η θ ss sz αk
  exact byc_fresh w hA hB hg hp pg pg' path next (retain f₀ fp) neg hi hl cover hc
    (am_closed w tz hz) hu pp (aq_quad w prod prod pp tt ss) pe qi (bhc_assoc w prod tz sz)
    (bhc_assoc w rx xk αk) earlier

#print axioms byc_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
