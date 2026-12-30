import HRCell
import HRJoin

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f i q : X}
variable {K L : X → X → X → Prop}
variable {W : X → X → X → (X → X → X → Prop) → Prop}

/-- Build one common graph for the free comparison and every supplied
    scalar table. At each join both proofs use the same split of the
    index sum and the same two graph pieces. -/
theorem hr_copy (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (word : HKWord Q e o K L i q W) :
    ∃ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop) (ι : α)
      (A B : X → X → (α → X) → (α → X) → Prop),
      HNCopy Q e o K L i q W I F ι A B ∧ HRDrive Q e o I F A := by
  refine word (fun q T => ∃ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop)
    (ι : α) (A B : X → X → (α → X) → (α → X) → Prop),
    HNCopy Q e o K L i q T I F ι A B ∧ HRDrive Q e o I F A) ?_ ?_
  · intro p b cov pe
    have rp := ad_axis w pe
    have np := (weak_quotient w hi (unit_one w hi).1 (am_one_live w) cov pe).1.2.1
    refine ⟨X,_,_,e,HKCell Q e o p,HNCell Q e o p,
      ⟨fun _ base _ => base p b cov pe,hk_ready_cell w rp,hm_seed_cell w,hm_needle_cell w,
      hm_keep_cell w rp,fun _ _ dd => hk_cell_fit w k' l' dd rp,hn_dual_cell w rp,hn_ports_cell w rp,?_⟩,
      hr_drive_cell w rp np⟩
    intro γ Λ δ step
    exact ⟨HNMove Q e o Λ δ p,hn_order_start cov pe,hn_move_law w step rp,hn_reach_cell w step rp np⟩
  rintro a T p b ⟨α,I,F,ι,A,B,⟨old,ready,seed,needle,keep,fit,dual,ports,tracks⟩,drive⟩ cov pa
  have rp := ad_axis w pa
  obtain ⟨ga,na⟩ := string_mark w hi (hk_at old o)
  have np := (weak_quotient w hi ga na cov pa).1.2.1
  have base := hk_ready_cell w rp
  obtain ⟨S,H,sum,cover,split⟩ := hk_index w ready.1 base.1 ready.2.1 base.2.1
  refine ⟨_,S,H,HKLeft e ι,HKJoin ι e A (HKCell Q e o p),HKJoin ι e B (HNCell Q e o p),
    ⟨fun U first next => next a T p b (old U first next) cov pa,
    hk_ready_join w ready base sum cover split,hm_seed_join w base.1 cover split seed,
    hm_needle_join w ready.1 base.1 cover split needle (hm_needle_cell w),
    hm_keep_join w cover (hk_cell_head w) base.2.1 keep (hm_keep_cell w rp),?_,
    hn_dual_join w split dual (hn_dual_cell w rp),hn_ports_join cover ports (hn_ports_cell w rp),?_⟩,
    hr_drive_join w cover split drive (hr_drive_cell w rp np)⟩
  · intro d z dd
    exact hk_append w cover split base.2.1 (hk_cell_head w) (fit d z dd)
      (hk_cell_fit w k' l' dd rp)
  intro γ Λ δ step
  obtain ⟨R,order,law,reach⟩ := tracks γ Λ δ step
  exact ⟨_,hn_order_append order cov pa,hn_then_law law (hn_move_law w step rp),
    hn_reach_join w cover (hk_cell_head w) base.2.1 ports reach (hn_reach_cell w step rp np)⟩

#print axioms hr_copy
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
