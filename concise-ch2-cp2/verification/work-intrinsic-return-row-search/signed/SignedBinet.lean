import SignedMinors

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

/-- The three-term contraction before adjoint and signature correction. -/
def hp_dot (Q : X → X → Prop) (e o : X) (A U : X × X × X) (r : X) :=
  ∃ i j k t, am_mul Q e o A.1 U.1 i ∧ am_mul Q e o A.2.1 U.2.1 j ∧
    am_mul Q e o A.2.2 U.2.2 k ∧ IntrinsicSum Q j k t ∧ IntrinsicSum Q i t r

theorem hp_dot_total (w : rw_marked Q e o f M D P)
    (h : hp_axes Q e A) (U : X × X × X) : ∃ r, hp_dot Q e o A U r := by
  obtain ⟨i,ai,_⟩ := am_total w h.1 U.1
  obtain ⟨j,bj,_⟩ := am_total w h.2.1 U.2.1
  obtain ⟨k,ck,_⟩ := am_total w h.2.2 U.2.2
  obtain ⟨t,jk⟩ := (an_group w).reversible.toProbeSum.total j k
  obtain ⟨r,it⟩ := (an_group w).reversible.toProbeSum.total i t
  exact ⟨r,i,j,k,t,ai,bj,ck,jk,it⟩

theorem hp_dot_swap (w : rw_marked Q e o f M D P)
    (h : hp_axes Q e U) (d' : hp_dot Q e o A U r) : hp_dot Q e o U A r := by
  obtain ⟨i,j,k,t,ai,bj,ck,jk,it⟩ := d'
  exact ⟨i,j,k,t,aq_comm w ai h.1,aq_comm w bj h.2.1,aq_comm w ck h.2.2,jk,it⟩

theorem hp_evaluate (w : rw_marked Q e o f M D P)
    (xa : hp_coords Q e o f A x) (zt : hp_coords Q e o f T z)
    (ct : hp_correct Q e o sign C T) (dot : hp_dot Q e o A C r) :
    hs_pair Q e o sign A.1 x T.1 z r := by
  obtain ⟨_,_,_,_,ai,bj,ck,jk,it⟩ := dot
  exact hp_expansion w xa zt ct ai bj ck jk it

/-- Cauchy-Binet for two rows in three coordinates. Each repeated index
    contributes zero. The six remaining terms pair into three products. -/
theorem hp_binet (w : rw_marked Q e o f M D P)
    (hu : hp_axes Q e U) (hv : hp_axes Q e V)
    (ab : hp_wedge Q e o A B C) (uv : hp_wedge Q e o U V W)
    (au : hp_dot Q e o A U i) (av : hp_dot Q e o A V j)
    (bu : hp_dot Q e o B U k) (bv : hp_dot Q e o B V l)
    (cw : hp_dot Q e o C W r) : hp_minor Q e o i j k l r := by
  obtain ⟨_,_,_,_,a₀,a₁,a₂,a₁₂,ai⟩ := au
  obtain ⟨_,_,_,_,b₀,b₁,b₂,b₁₂,bj⟩ := av
  obtain ⟨_,_,_,_,x₀,x₁,x₂,x₁₂,xk⟩ := bu
  obtain ⟨_,_,_,_,y₀,y₁,y₂,y₁₂,yl⟩ := bv
  obtain ⟨d₀,d₁,d₂,tail,c₀,c₁,c₂,dt,dr⟩ := cw
  have h₀ := hp_minor_self w hu.1 hv.1 a₀ b₀ x₀ y₀
  have h₁ := hp_minor_self w hu.2.1 hv.2.1 a₁ b₁ x₁ y₁
  have h₂ := hp_minor_self w hu.2.2 hv.2.2 a₂ b₂ x₂ y₂
  obtain ⟨m₁₂,m₂₁,h₁₂,h₂₁,s₀⟩ := hp_cross_pair w hv.2.1 hv.2.2 ab.1 uv.1
    a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ c₀
  obtain ⟨m₂₀,m₀₂,h₂₀,h₀₂,s₁⟩ := hp_cross_pair w hv.2.2 hv.1 ab.2.1 uv.2.1
    a₂ b₂ a₀ b₀ x₂ y₂ x₀ y₀ c₁
  obtain ⟨m₀₁,m₁₀,h₀₁,h₁₀,s₂⟩ := hp_cross_pair w hv.1 hv.2.1 ab.2.2 uv.2.2
    a₀ b₀ a₁ b₁ x₀ y₀ x₁ y₁ c₂
  have g := an_group w
  obtain ⟨r₀,row₀⟩ := g.reversible.toProbeSum.total m₀₁ m₀₂
  obtain ⟨r₁,row₁⟩ := g.reversible.toProbeSum.total m₁₀ m₁₂
  obtain ⟨r₂,row₂⟩ := g.reversible.toProbeSum.total m₂₀ m₂₁
  obtain ⟨v,col⟩ := g.reversible.toProbeSum.total m₁₀ m₂₀
  obtain ⟨z,last⟩ := g.reversible.toProbeSum.total v d₀
  have mid := raq_medial w col s₀ row₁ row₂ last
  have top := raq_medial w s₂ (an_swap w s₁) row₀ col (an_swap w dt)
  have all := az_rotate w top last (an_swap w dr)
  have p₀ := hp_minor_right w h₀ (hp_minor_right w h₀₁ h₀₂ x₁₂ y₁₂ row₀)
    xk yl (g.reversible.toProbeSum.zero g.origin r₀).1
  have p₁ := hp_minor_right w h₁₀
    (hp_minor_right w h₁ h₁₂ x₁₂ y₁₂ (g.reversible.toProbeSum.zero g.origin m₁₂).1) xk yl row₁
  have p₂ := hp_minor_right w h₂₀
    (hp_minor_right w h₂₁ h₂ x₁₂ y₁₂ (g.reversible.toProbeSum.zero g.origin m₂₁).2) xk yl row₂
  exact hp_minor_left w p₀ (hp_minor_left w p₁ p₂ a₁₂ b₁₂ mid) ai bj all

#print axioms hp_dot
#print axioms hp_dot_total
#print axioms hp_dot_swap
#print axioms hp_evaluate
#print axioms hp_binet
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
