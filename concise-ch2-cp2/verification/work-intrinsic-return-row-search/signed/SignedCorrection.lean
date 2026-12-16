import SignedBinet

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {A B C F G T U V W Z : X × X × X}

theorem hp_correct_rev (w : rw_marked Q e o f M D P)
    (ct : hp_correct Q e o sign C T) : hp_correct Q e o sign T C := by
  obtain ⟨_,_,ca,di,ej,ib,jc⟩ := ct
  obtain ⟨u,du⟩ := hs_sign_total w sign C.2.1
  obtain ⟨v,ev⟩ := hs_sign_total w sign C.2.2
  exact ⟨u,v,am_star_rev w ca,hs_sign_star w (am_star_rev w di) ib du,
    hs_sign_star w (am_star_rev w ej) jc ev,hs_reverse_sign w du,hs_reverse_sign w ev⟩

theorem hp_epsilon (w : rw_marked Q e o f M D P)
    (el : hs_sign Q o sign e l) (ab : hs_sign Q o sign a b) : am_mul Q e o l a b := by
  cases sign with
  | true => exact am_move w am_one_left el am_refl ab
  | false => exact (an_left w el).mpr ab

theorem hp_minor_star (w : rw_marked Q e o f M D P)
    (h : hp_minor Q e o a b x y r)
    (ai : am_star Q e o a i) (bj : am_star Q e o b j)
    (xu : am_star Q e o x u) (yv : am_star Q e o y v) (rt : am_star Q e o r t) :
    hp_minor Q e o i j u v t := by
  obtain ⟨p,q,ay,bx,sum⟩ := h
  obtain ⟨c,iv,_⟩ := am_total w (am_star_axis w (am_star_rev w ai)) v
  obtain ⟨d,ju,_⟩ := am_total w (am_star_axis w (am_star_rev w bj)) u
  obtain ⟨z,dt⟩ := (an_group w).reversible.toProbeSum.total d t
  have pc := ac_star_product w ai yv ay iv
  have pz := ap_star_add w (ac_star_product w bj xu bx ju) rt sum dt
  exact ⟨c,d,iv,ju,(ag_rows w am_refl am_refl (am_star_congr w pz pc am_refl)).mp dt⟩

theorem hp_columns (w : rw_marked Q e o f M D P)
    (rx : Aligned Q e x) (rj : Aligned Q e j)
    (h : hp_minor Q e o a b x y r) (lk : am_mul Q e o l k m)
    (la : am_mul Q e o l a i) (lx : am_mul Q e o l x u)
    (kb : am_mul Q e o k b j) (ky : am_mul Q e o k y v)
    (mr : am_mul Q e o m r t) : hp_minor Q e o i j u v t :=
  hp_transpose w rj (hp_minor_scale w (hp_transpose w rx h) lk la lx kb ky mr)

/-- The correction J applied to conjugate coordinates acts on the three
    alternating minors by the very same J. The first minor gets two signs. -/
theorem hp_correct_wedge (w : rw_marked Q e o f M D P)
    (au : hp_correct Q e o sign A U) (bv : hp_correct Q e o sign B V)
    (ct : hp_correct Q e o sign C T) (ab : hp_wedge Q e o A B C) :
    hp_wedge Q e o U V T := by
  obtain ⟨_,_,a₀,a₁,a₂,u₁,u₂⟩ := au
  obtain ⟨_,_,b₀,b₁,b₂,v₁,v₂⟩ := bv
  obtain ⟨_,_,c₀,c₁,c₂,t₁,t₂⟩ := ct
  obtain ⟨l,el⟩ := hs_sign_total w sign e
  have ll := hp_epsilon w el (hs_reverse_sign w el)
  have p₁ := hp_epsilon w el u₁
  have p₂ := hp_epsilon w el u₂
  have q₁ := hp_epsilon w el v₁
  have q₂ := hp_epsilon w el v₂
  have axis {a b : X} (h : am_star Q e o a b) := am_star_axis w (am_star_rev w h)
  exact ⟨hp_columns w (axis b₁) (am_closed w p₂ (axis a₂))
      (hp_minor_star w ab.1 a₁ a₂ b₁ b₂ c₀) ll p₁ q₁ p₂ q₂ am_one_left,
    hp_columns w (axis b₂) (axis a₀) (hp_minor_star w ab.2.1 a₂ a₀ b₂ b₀ c₁)
      (am_one_right w (ad_axis w ll)) p₂ q₂ am_one_left am_one_left (hp_epsilon w el t₁),
    hp_columns w (axis b₀) (am_closed w p₁ (axis a₁))
      (hp_minor_star w ab.2.2 a₀ a₁ b₀ b₁ c₂) am_one_left am_one_left am_one_left p₁ q₁
      (hp_epsilon w el t₂)⟩

#print axioms hp_correct_rev
#print axioms hp_epsilon
#print axioms hp_minor_star
#print axioms hp_columns
#print axioms hp_correct_wedge
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
