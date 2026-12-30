import BYxModel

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
variable {L : X}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- Cancel the prime while it divides both cleared entries. If the
    denominator still contains it, no residue can represent this row. -/
theorem byy_short_reduce (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (rx : ZRational Q e o x) :
    (∃ a, rc_count Q e o a ∧ Smaller Q e o a p ∧ BVAt Q e o p x a) ∨
      (∀ a, rc_count Q e o a → ¬ BVAt Q e o p x a) := by
  obtain ⟨d,u,hd,nd,hu,dx⟩ := rx
  let result := (∃ a, rc_count Q e o a ∧ Smaller Q e o a p ∧ BVAt Q e o p x a) ∨
    (∀ a, rc_count Q e o a → ¬ BVAt Q e o p x a)
  refine row_count_descent w (fun b => ∀ v, ¬ SameRow Q b o →
    Whole Q e o v → am_mul Q e o b x v → result) ?_ hd u nd hu dx
  intro b hb ih v nb hv bx
  rcases cd_decide w hp.1 hb with ⟨c,hc,pc⟩|miss
  · rcases bpo_decide w hp hv with ⟨r,hr,pr⟩|odd
    · obtain ⟨s,cx,_⟩ := am_total w (cd_axis w hc) x
      have sr := (am_cancel w hp.2.1 (bhc_assoc w pc cx bx) pr).mpr am_refl
      have drop := cd_drop w hc hp.1 nb (aq_comm w pc (cd_axis w hc)) hp.2.2.1
      exact ih c hc drop r (fun co => nb ((am_zero w pc).mpr (.inr co))) hr
        (am_move w cx am_refl am_refl sr)
    refine .inr ?_
    rintro a ha ⟨z,az,null⟩
    obtain ⟨k,hk,ba⟩ := cd_mul w hb ha
    obtain ⟨t,bz,_⟩ := am_total w (cd_axis w hb) z
    have pk : BPEven Q e o p k := bp_even_times w ⟨c,.inl hc,pc⟩ (.inl ha) ba
    exact odd ((bcv_null w hp hv).mp (bv_null_add w hp ((bcv_null w hp (.inl hk)).mpr pk)
      (bv_null_scale w (.inl hb) null bz) (ag_distrib w az ba bz bx)))
  exact .inl (bv_reduce w hp hb miss hv bx)

/-- When both reductions exist, the actual cubic supplies the hit.
    If either coordinate fails, the pair occupies no position. -/
theorem byy_short_cell (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hp : CountPrime Q e o p)
    (pp : am_mul Q e o p p m) (pt : BUPoint Q e o A B x y) :
    (∃ t, BVCell Q e o p x y t ∧ BQSeen Q e o (BUHit Q e o A B p) m t) ∨
      (∀ t, ¬ BVCell Q e o p x y t) := by
  rcases byy_short_reduce w hp pt.1 with ⟨a,ha,ap,xa⟩|no
  · rcases byy_short_reduce w hp pt.2.1 with ⟨b,hb,bp,yb⟩|no
    · obtain ⟨t,ht,nt,tm,atT,_⟩ := (bq_grid w hp.1 hp.2.1 pp).2 a b ha hb ap bp
      have cell : BVCell Q e o p x y t := ⟨a,b,atT,ap,bp,xa,yb⟩
      exact .inl ⟨t,cell,ht,nt,tm,bv_hit w hA hB hp pt cell⟩
    refine .inr ?_
    rintro _ ⟨_,b,⟨_,_,div⟩,_,_,_,yb⟩
    exact no b div.1 yb
  refine .inr ?_
  rintro _ ⟨a,_,⟨_,_,div⟩,_,_,xa,_⟩
  exact no a div.2.1 xa

/-- Earlier marks may coincide at this prime. Membership in the set
    of occupied positions can still be decided at every row. -/
theorem byy_short_marks (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hp : CountPrime Q e o p)
    (list : BCuList Q e o A B i F) (t : X) :
    BVMarked Q e o p F t ∨ ¬ BVMarked Q e o p F t := by
  obtain ⟨m,_,pp⟩ := cd_mul w hp.1 hp.1
  refine list (fun _ H => BVMarked Q e o p H t ∨ ¬ BVMarked Q e o p H t) ?_ ?_
  · exact fun _ _ => .inr (fun ⟨_,_,bad,_⟩ => bad.elim)
  intro _ _ H x y prev _ pt _
  rcases prev with yes|no
  · exact .inl ((blf_mark w).mpr (.inl yes))
  rcases byy_short_cell w hA hB hp pp pt with ⟨u,cell,_⟩|absent
  · rcases hs_row_cases w u t with ut|miss
    · exact .inl ((blf_mark w).mpr (.inr (bv_cell_move w cell am_refl am_refl ut)))
    exact .inr (fun hit => miss (bv_cell_same w hp pp cell (((blf_mark w).mp hit).resolve_left no)))
  exact .inr (fun hit => absent t (((blf_mark w).mp hit).resolve_left no))

#print axioms byy_short_reduce
#print axioms byy_short_cell
#print axioms byy_short_marks
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
