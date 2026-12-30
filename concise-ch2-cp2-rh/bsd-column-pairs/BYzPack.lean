import BYzPackCell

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

/-- Every nonzero input carries the same weight at its image.
    Splitting the scan by that image charges each target at most
    k times, even if zero has the same image as another input. -/
theorem byz_pack (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (map : BCvRange Q e o p R)
    (cap : ∀ (C : X → Prop) t u j, rc_count Q e o t → Smaller Q e o t p →
      BCvRow Q e o p C (fun x => R x t) → CountRead Q e o C p u j → Within Q e o u k)
    (data : BYzData Q e o F)
    (pos : ∀ x v, rc_count Q e o x → F x v → rc_count Q e o v)
    (read : BYzSum Q e o p F s) (ha : rc_count Q e o a)
    (law : ∀ x t v, rc_count Q e o x → Smaller Q e o x p → ¬ SameRow Q x o →
      rc_count Q e o t → Smaller Q e o t p → R x t → F t v → SameRow Q a v)
    (le : IntrinsicSum Q l e p) (hl : rc_count Q e o l) (hk : rc_count Q e o k)
    (la : am_mul Q e o l a b) (ks : am_mul Q e o k s c) : Within Q e o b c := by
  obtain ⟨_,full⟩ := bcv_full w hp.1
  have seen : BQSeen Q e o (fun _ => SameRow Q e e) p e :=
    ⟨count_one w,am_one_live w,⟨l,hl,an_swap w le⟩,am_refl⟩
  obtain ⟨_,i,rest,eq⟩ := bt_take w full (fun _ _ _ _ => am_refl) seen
  have scan := bce_read_move w rest (rc_injective w eq le am_refl)
  let S := fun x => SameRow Q e e ∧ ¬ SameRow Q x e
  have labels := bcv_steps (C:=S) w map
  refine read (fun n r => Within Q e o n p → ∀ V : X → Prop,
    BCvPrefix Q e o n p S (BCvStep Q e o p R) V → ∀ l i b c,
      CountRead Q e o V p l i → am_mul Q e o l a b → am_mul Q e o k r c →
        Within Q e o b c) ?_ ?_ (bo_inside w) S (bcv_tally_full labels) l i b c scan la ks
  · intro n r no ro _ V pre l i b c grid la kr
    have bo := (am_zero w la).mpr (.inl (bcv_tally_empty w no pre grid))
    have co := (am_zero w kr).mpr (.inr ro)
    exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_trans bo (am_rev co))⟩
  intro t n r s ht prev tn step np V pre l i b c grid la ks
  obtain ⟨_,v,⟨x,xn,xv⟩,rv⟩ :=
    step.resolve_right (fun miss => miss.1 (cd_zero w (rc_succ ht tn) am_refl))
  obtain ⟨W,Y,d,u,j,h,old,piece,left,right,du⟩ := bcv_tally_split w labels ht tn pre grid
  obtain ⟨b₁,_,da⟩ := cd_mul w (count_read_counts w left).2.1 ha
  obtain ⟨b₂,_,ua⟩ := cd_mul w (count_read_counts w right).2.1 ha
  obtain ⟨c₁,kr,_⟩ := am_total w (cd_axis w hk) r
  obtain ⟨c₂,kv,_⟩ := am_total w (cd_axis w hk) v
  have before := prev (within_trans w ⟨e,count_one w,tn⟩ np) W old d j b₁ c₁ left da kr
  have tp := bh_up w ⟨e,count_one w,am_one_live w,tn⟩ np
  have tx := rc_injective w tn xn am_refl
  have hv := pos x v (count_move w ht tx) xv
  obtain ⟨y,ty⟩ := data.1 t ht
  have yv := data.2.2 t x y v ht tx ty xv
  have last := byz_pack_cell w hp map cap ht tp ha hk hv
    (fun z hz zp nz zt => am_trans (law z t y hz zp nz ht tp zt ty) yv)
    piece right ua kv
  exact bds_harmonic_add w before last (ad_right w (an_group w) du da ua la)
    (ag_distrib w rv kr kv ks)

#print axioms byz_pack
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
