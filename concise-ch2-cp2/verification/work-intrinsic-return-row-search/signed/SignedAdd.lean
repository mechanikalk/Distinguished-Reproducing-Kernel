import SignedBasis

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
variable {H : X × X × X}

def hp_add (Q : X → X → Prop) (A B C : X × X × X) :=
  IntrinsicSum Q A.1 B.1 C.1 ∧ IntrinsicSum Q A.2.1 B.2.1 C.2.1 ∧
    IntrinsicSum Q A.2.2 B.2.2 C.2.2

theorem hp_add_total (w : rw_marked Q e o f M D P) (A B : X × X × X) :
    ∃ C, hp_add Q A B C := by
  have g := an_group w
  obtain ⟨i,s₀⟩ := g.reversible.toProbeSum.total A.1 B.1
  obtain ⟨j,s₁⟩ := g.reversible.toProbeSum.total A.2.1 B.2.1
  obtain ⟨k,s₂⟩ := g.reversible.toProbeSum.total A.2.2 B.2.2
  exact ⟨(i,j,k),s₀,s₁,s₂⟩

theorem hp_correct_add (w : rw_marked Q e o f M D P)
    (ct : hp_correct Q e o sign C T) (gu : hp_correct Q e o sign G U)
    (cg : hp_add Q C G W) (tu : hp_add Q T U V) : hp_correct Q e o sign W V := by
  obtain ⟨_,_,a,b,c,ib,jc⟩ := ct
  obtain ⟨_,_,d',h,k,xh,yk⟩ := gu
  obtain ⟨l,ix,lv⟩ := hp_sign_sum w (hs_reverse_sign w ib) (hs_reverse_sign w xh) tu.2.1
  obtain ⟨m,jy,mv⟩ := hp_sign_sum w (hs_reverse_sign w jc) (hs_reverse_sign w yk) tu.2.2
  exact ⟨l,m,ap_star_add w a d' cg.1 tu.1,ap_star_add w b h cg.2.1 ix,
    ap_star_add w c k cg.2.2 jy,lv,mv⟩

theorem hp_pole_left (w : rw_marked Q e o f M D P)
    (ab : hp_wedge Q e o A B C) (fb : hp_wedge Q e o F B G)
    (ct : hp_correct Q e o sign C T) (gu : hp_correct Q e o sign G U)
    (af : hp_add Q A F H) (tu : hp_add Q T U V) :
    ∃ W, hp_wedge Q e o H B W ∧ hp_correct Q e o sign W V := by
  obtain ⟨W,cg⟩ := hp_add_total w C G
  exact ⟨W,⟨hp_minor_left w ab.1 fb.1 af.2.1 af.2.2 cg.1,
    hp_minor_left w ab.2.1 fb.2.1 af.2.2 af.1 cg.2.1,
    hp_minor_left w ab.2.2 fb.2.2 af.1 af.2.1 cg.2.2⟩,hp_correct_add w ct gu cg tu⟩

theorem hp_pole_right (w : rw_marked Q e o f M D P)
    (ab : hp_wedge Q e o A B C) (af : hp_wedge Q e o A F G)
    (ct : hp_correct Q e o sign C T) (gu : hp_correct Q e o sign G U)
    (bf : hp_add Q B F H) (tu : hp_add Q T U V) :
    ∃ W, hp_wedge Q e o A H W ∧ hp_correct Q e o sign W V := by
  obtain ⟨W,cg⟩ := hp_add_total w C G
  exact ⟨W,⟨hp_minor_right w ab.1 af.1 bf.2.1 bf.2.2 cg.1,
    hp_minor_right w ab.2.1 af.2.1 bf.2.2 bf.1 cg.2.1,
    hp_minor_right w ab.2.2 af.2.2 bf.1 bf.2.1 cg.2.2⟩,hp_correct_add w ct gu cg tu⟩

theorem hp_pole_scale (w : rw_marked Q e o f M D P)
    (ab : hp_wedge Q e o A B C) (ct : hp_correct Q e o sign C T)
    (lk : am_mul Q e o l k r) (rm : am_star Q e o r m)
    (la : hp_smul Q e o l A U) (kb : hp_smul Q e o k B V) (mt : hp_smul Q e o m T Z) :
    ∃ W, hp_wedge Q e o U V W ∧ hp_correct Q e o sign W Z := by
  obtain ⟨W,rc⟩ := hp_smul_total w (am_star_axis w rm) C
  exact ⟨W,⟨hp_minor_scale w ab.1 lk la.2.1 la.2.2 kb.2.1 kb.2.2 rc.1,
    hp_minor_scale w ab.2.1 lk la.2.2 la.1 kb.2.2 kb.1 rc.2.1,
    hp_minor_scale w ab.2.2 lk la.1 la.2.1 kb.1 kb.2.1 rc.2.2⟩,hp_correct_scale w ct rm rc mt⟩

#print axioms hp_add
#print axioms hp_add_total
#print axioms hp_correct_add
#print axioms hp_pole_left
#print axioms hp_pole_right
#print axioms hp_pole_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
