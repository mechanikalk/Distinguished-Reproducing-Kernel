import BYgPack
import BCeMarks
import BCvInject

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

/-- The signed second difference fixes the actual final grid count. -/
theorem byg_count (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (grid : BYgGrid Q e o A B h i G p m r c) :
    ∃ s, CountRead Q e o (BUHit Q e o A B p) m c s := by
  obtain ⟨hp,ph,pp,⟨_,⟨ar,br,_⟩,_⟩,_,v,t,jump,pi,cv⟩ := grid
  have hA := be_integer w ar
  have hB := be_integer w br
  obtain ⟨a,s,read,_⟩ := bye_scan w kc lc hA hB hp (count_mul w hp.1 hp.1 pp)
  have av := (bye_end w kc lc hA hB mask hp ph pp read path pi v).mp jump
  have ac := (an_group w).cancel (an_swap w av) (an_swap w cv) am_refl
  exact ⟨s,bce_read_move w (bv_scan read (fun _ => bb_hit w kc lc)) ac⟩

theorem byg_limit (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (ar : Box Q e o A r) (br : Box Q e o B r)
    (hp : CountPrime Q e o p) (wide : BCeWide Q e o r p) (pp : am_mul Q e o p p m)
    (grid : CountRead Q e o (BUHit Q e o A B p) m c s)
    (pack : BYgPack Q e o r (BUPoint Q e o A B) C n) : Within Q e o n c := by
  obtain ⟨F,list,all⟩ := pack
  obtain ⟨u,scan,_⟩ := bce_marks w hr hp wide pp list
  refine bcv_inject (R:=SameRow Q) w scan grid ?_ ?_
  · rintro t ⟨ht,nt,tm,x,y,xy,cell⟩
    exact ⟨t,ht,nt,tm,fun _ ts => bv_hit w (be_integer w ar) (be_integer w br) hp
      (all x y xy).1 (bv_cell_move w cell am_refl am_refl ts),am_refl⟩
  exact fun _ _ _ _ _ _ ix jy same => am_trans ix (am_trans same (am_rev jy))

#print axioms byg_count
#print axioms byg_limit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
