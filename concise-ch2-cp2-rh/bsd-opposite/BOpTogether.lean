import BOpSlice
import BOpBlock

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

/-- At the next depth use the same spacing for every representative
    of that reading. Then refine the class common to the earlier depths. -/
theorem bop_together (w : rw_marked Q e o f M D P) (src : BOData Q e o F)
    (slices : ∀ i G, BORepeat Q e o F i G → ¬ SameRow Q i o → BOpSlice Q e o F G i)
    (hg : rc_count Q e o g) (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) (hn : rc_count Q e o n)
    (hs : rc_count Q e o s) :
    ∃ a u, rc_count Q e o a ∧ rc_count Q e o u ∧ ¬ SameRow Q u o ∧
      (∀ z, CongruentCount Q e o u z a → CongruentCount Q e o k z g) ∧
      ∀ i G, BORepeat Q e o F i G → ¬ SameRow Q i o → Within Q e o i s →
      ∀ z j c x y, rc_count Q e o z → CongruentCount Q e o u z a →
        rc_count Q e o j → Within Q e o j n → IntrinsicSum Q z j c →
          G c x → am_mul Q e o m x y → Box Q e o y c := by
  refine rc_induct hs (fun s =>
    ∃ a u, rc_count Q e o a ∧ rc_count Q e o u ∧ ¬ SameRow Q u o ∧
      (∀ z, CongruentCount Q e o u z a → CongruentCount Q e o k z g) ∧
      ∀ i G, BORepeat Q e o F i G → ¬ SameRow Q i o → Within Q e o i s →
      ∀ z j c x y, rc_count Q e o z → CongruentCount Q e o u z a →
        rc_count Q e o j → Within Q e o j n → IntrinsicSum Q z j c →
          G c x → am_mul Q e o m x y → Box Q e o y c) ?_ ?_
  · intro s so
    refine ⟨g,k,hg,hk,nk,fun _ zg => zg,?_⟩
    rintro i G path ni ⟨v,hv,iv⟩
    exact (ni (ro_proper w (roc_nonnegative w (bo_layer w src path).1)
      (roc_nonnegative w hv) ((ag_rows w am_refl am_refl so).mp iv)).1).elim
  rintro r s hr ⟨a,u,ha,hu,nu,sub,old⟩ rs
  obtain ⟨H,way⟩ := bo_supply (F:=F) (rc_succ hr rs)
  have data := (bo_layer w src way).2
  have layer := slices s H way (roc_live w hr rs)
  obtain ⟨b,v,hb,hv,nv,prev,hit⟩ := bop_block (m:=m)
      (G:=fun j x => ∃ i G, BORepeat Q e o F i G ∧ SameRow Q i s ∧ G j x)
      w hn ha hu nu (by
    intro t l ht nt hl
    obtain ⟨d,y,active,ld,avoid,bound,_⟩ := layer m t l hm nm ht nt hl
    have hd := active.1
    have nd := active.2.1
    refine ⟨d,hd,nd,ld,avoid,?_⟩
    rintro q j x z hq nq clean dq ⟨i,G,path,eq,gx⟩ mx
    have hj := count_mul w hd hq dq
    have nj := aq_live w dq nd nq
    obtain ⟨f₁,hf⟩ := data.1 j hj nj
    have same := (bo_layers w src src path way eq).mpr
      (fun x _ _ hx nx => src.2.2 x x _ _ hx nx am_refl)
    exact bound q j f₁ z hq nq clean dq hf
      (am_move w mx am_refl (same j x f₁ hj nj gx hf) am_refl))
  refine ⟨b,v,hb,hv,nv,fun z zb => sub z (prev z zb),?_⟩
  rintro i G path ni ⟨h,hh,ih⟩ z j c x y hz zb hj jn zj gx mx
  rcases rc_cases hh with ho|⟨t,ht,te⟩
  · exact hit z j c x y hz zb hj jn zj ⟨i,G,path,(rc_add_zero w ho).mp ih,gx⟩ mx
  obtain ⟨l,it⟩ := (an_group w).reversible.toProbeSum.total i t
  have lr := rc_injective w (defect_assoc w it te ih) rs am_refl
  exact old i G path ni ⟨t,ht,(ag_rows w am_refl am_refl lr).mp it⟩
    z j c x y hz (prev z zb) hj jn zj gx mx

#print axioms bop_together
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
