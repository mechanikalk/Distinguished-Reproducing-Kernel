import HXReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f i q : X} {K L : X → X → X → Prop}
variable {α β : Type} {I : α → Prop} {J : β → Prop} {ι : α} {κ : β}
variable {S₀ : ((X → X → X) × α × β) → Prop}
variable {C₀ : X → X → X → X → X → X → X → X → X → X → Prop}

/-- Pointwise witnesses at the active positions form a single table. -/
def HYChoose {α : Type} (I : α → Prop) (X : Type) : Prop :=
  ∀ T : α → X → Prop, (∀ j, I j → ∃ x, T j x) → ∃ φ : α → X, ∀ j, I j → T j (φ j)

theorem hy_choose_cell : HYChoose (fun j => False ∨ j = ι) X := by
  intro T each
  obtain ⟨x,hit⟩ := each ι (.inr rfl)
  refine ⟨fun _ => x,?_⟩
  rintro j (bad|rfl)
  · exact bad.elim
  exact hit

/-- The two selectors combine the witnesses without comparing indices. -/
theorem hy_choose_join (cover : HKCover I J ι κ S₀)
    (left : HYChoose I X) (right : HYChoose J X) : HYChoose S₀ X := by
  intro T each
  obtain ⟨φ,one⟩ := left (fun i => T (HKLeft κ i))
    (fun i hi => each _ ((cover _).mpr (.inl ⟨i,hi,rfl⟩)))
  obtain ⟨ψ,two⟩ := right (fun i => T (HKRight ι i))
    (fun i hi => each _ ((cover _).mpr (.inr ⟨i,hi,rfl⟩)))
  refine ⟨HKPut φ ψ,?_⟩
  intro j hj
  rcases (cover j).mp hj with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩
  · exact one i hi
  exact two i hi

/-- Carry the witness table construction along the same sequence that
    produces the graph and its simultaneous readings. -/
theorem hy_copy (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (seq : HVSequence Q e o i q C₀) :
    (q = e ∧ C₀ = HVId e o) ∨
    ∃ (W : X → X → X → (X → X → X → Prop) → Prop)
      (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop) (ι : α)
      (A B : X → X → (α → X) → (α → X) → Prop),
      HVCopy Q e o K L i q C₀ W I F ι A B ∧ HYChoose I X := by
  have eq : ∀ x, Gaussian Q e o i x ↔ Gaussian Q e o i x := fun _ => Iff.rfl
  refine seq (fun q C => (q = e ∧ C = HVId e o) ∨
    ∃ (W : X → X → X → (X → X → X → Prop) → Prop)
      (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop) (ι : α)
      (A B : X → X → (α → X) → (α → X) → Prop),
      HVCopy Q e o K L i q C W I F ι A B ∧ HYChoose I X) (.inl ⟨rfl,rfl⟩) ?_
  intro a C p b n prev hp pa pn
  have rp := ad_axis w pa
  have np := hp.2.1
  right
  rcases prev with ⟨ae,rfl⟩|⟨T,α,I,F,ι,A,B,copy,select⟩
  · subst a
    have cov := (residual_prime_iff w hi eq (unit_one w hi).1 (am_one_live w)).mpr ⟨p,hp,pa⟩
    refine ⟨fun d x y E => E = WeakEdge Q e o K L d p x y,X,_,_,e,HKCell Q e o p,HNCell Q e o p,
      ⟨⟨fun _ base _ => base p b cov pa,hk_ready_cell w rp,hm_seed_cell w,hm_needle_cell w,
      hm_keep_cell w rp,fun _ _ dd => hk_cell_fit w k' l' dd rp,hn_dual_cell w rp,hn_ports_cell w rp,?_⟩,
      hr_drive_cell w rp np,?_⟩,hy_choose_cell⟩
    · intro γ Λ δ step
      exact ⟨HNMove Q e o Λ δ p,hn_order_start cov pa,hn_move_law w step rp,hn_reach_cell w step rp np⟩
    rintro z rz _ _ _ _ _ _ _ _ ⟨_,_,_,_,_,_,_,_,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,one,two⟩
    exact hv_first w pn np pa rz one two
  obtain ⟨⟨old,ready,seed,needle,keep,fit,dual,ports,tracks⟩,drive,pair⟩ := copy
  obtain ⟨ga,na⟩ := string_mark w hi (hk_at old o)
  have cov := (residual_prime_iff w hi eq ga na).mpr ⟨p,hp,pa⟩
  have base := hk_ready_cell w rp
  obtain ⟨S,H₀,sum,cover,split⟩ := hk_index w ready.1 base.1 ready.2.1 base.2.1
  refine ⟨fun d => AppendEdge Q e o K L d p (T d),_,S,H₀,HKLeft e ι,
    HKJoin ι e A (HKCell Q e o p),HKJoin ι e B (HNCell Q e o p),
    ⟨⟨fun U first next => next a T p b (old U first next) cov pa,
    hk_ready_join w ready base sum cover split,hm_seed_join w base.1 cover split seed,
    hm_needle_join w ready.1 base.1 cover split needle (hm_needle_cell w),
    hm_keep_join w cover (hk_cell_head w) base.2.1 keep (hm_keep_cell w rp),?_,
    hn_dual_join w split dual (hn_dual_cell w rp),hn_ports_join cover ports (hn_ports_cell w rp),?_⟩,
    hr_drive_join w cover split drive (hr_drive_cell w rp np),?_⟩,
    hy_choose_join cover select hy_choose_cell⟩
  · intro d z dd
    exact hk_append w cover split base.2.1 (hk_cell_head w) (fit d z dd)
      (hk_cell_fit w k' l' dd rp)
  · intro γ Λ δ step
    obtain ⟨R,order,law,reach⟩ := tracks γ Λ δ step
    exact ⟨_,hn_order_append order cov pa,hn_then_law law (hn_move_law w step rp),
      hn_reach_join w cover (hk_cell_head w) base.2.1 ports reach (hn_reach_cell w step rp np)⟩
  rintro z rz _ _ _ _ _ _ _ _ ⟨_,_,_,_,_,_,_,_,val,one,two⟩
  exact hv_more w cover split pn np pa (gaussian_axis w ga) rz
    (pair _ rz _ _ _ _ _ _ _ _ val) one two

#print axioms HYChoose
#print axioms hy_choose_cell
#print axioms hy_choose_join
#print axioms hy_copy
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
