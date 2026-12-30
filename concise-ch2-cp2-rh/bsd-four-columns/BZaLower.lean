import BZaLowerScan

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

variable {a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ x₂ y₂ z₂ : X}
variable {F₄ G₄ H₄ : X → X → X → X → X → Prop}

/-- A nonempty part of the source scan gives the pointwise lower
    bound. Its size is bounded by the full multiplicity of the label. -/
theorem bza_pack_cell (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (map : BCvRange Q e o p R)
    (cap : ∀ (C : X → Prop) t u j, rc_count Q e o t → Smaller Q e o t p →
      BCvRow Q e o p C (fun x => R x t) → CountRead Q e o C p u j → Within Q e o u k)
    (ht : rc_count Q e o t) (tp : Smaller Q e o t p)
    (ha : rc_count Q e o a) (hk : rc_count Q e o k) (hv : rc_count Q e o v)
    (law : ∀ x, rc_count Q e o x → Smaller Q e o x p → ¬ SameRow Q x o → R x t →
      Within Q e o a v)
    (piece : ∀ i, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o i p →
      (C i ↔ (SameRow Q e e ∧ ¬ SameRow Q i e) ∧ BCvStep Q e o p R i t))
    (read : CountRead Q e o C p u j)
    (ua : am_mul Q e o u a b) (kv : am_mul Q e o k v c) : Within Q e o b c := by
  rcases bt_pick w read with uo|⟨i,hi,ni,ip,hit⟩
  · have bo := (am_zero w ua).mpr (.inl uo)
    exact ⟨c,count_mul w hk hv kv,an_swap w ((rc_add_zero w bo).mpr am_refl)⟩
  obtain ⟨⟨_,ne⟩,_,_,x,xi,xt⟩ := (piece i hi ni ip).mp hit
  have nx : ¬ SameRow Q x o := fun xo => ne (am_rev
    ((rc_add_zero w xo).mp (an_swap w xi)))
  have av := law x (byz_before w hi ni xi) (bh_up w ⟨e,count_one w,am_one_live w,xi⟩ ip) nx xt
  have uk := byz_pack_cap w hp map cap ht tp
    (fun i h => ((piece i h.1 h.2.1 h.2.2.1).mp h.2.2.2).2) read
  obtain ⟨_,_,ka⟩ := cd_mul w hk ha
  exact within_trans w (be_mono w ha uk (aq_comm w ua (cd_axis w ha))
    (aq_comm w ka (cd_axis w ha))) (be_mono w hk av ka kv)

/-- Split the scan by target as in byz_pack, now allowing every
    visited target to carry more than the common lower bound. -/
theorem bza_pack (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (map : BCvRange Q e o p R)
    (cap : ∀ (C : X → Prop) t u j, rc_count Q e o t → Smaller Q e o t p →
      BCvRow Q e o p C (fun x => R x t) → CountRead Q e o C p u j → Within Q e o u k)
    (data : BYzData Q e o F)
    (pos : ∀ x v, rc_count Q e o x → F x v → rc_count Q e o v)
    (read : BYzSum Q e o p F s) (ha : rc_count Q e o a)
    (law : ∀ x t v, rc_count Q e o x → Smaller Q e o x p → ¬ SameRow Q x o →
      rc_count Q e o t → Smaller Q e o t p → R x t → F t v → Within Q e o a v)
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
  have last := bza_pack_cell w hp map cap ht tp ha hk hv
    (fun z hz zp nz zt => within_trans w (law z t y hz zp nz ht tp zt ty)
      ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr yv⟩) piece right ua kv
  exact bds_harmonic_add w before last (ad_right w (an_group w) du da ua la)
    (ag_distrib w rv kr kv ks)

#print axioms bza_pack_cell
#print axioms bza_pack

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
