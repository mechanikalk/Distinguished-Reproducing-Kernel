import BSqReturn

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

/-- A nonzero common factor can be removed. Construct the unscaled
    residual and compare it pointwise with the given thin row. -/
theorem bsr_unscale (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (ha : rc_count Q e o a) (hb : rc_count Q e o b)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (da : am_mul Q e o d a v) (db : am_mul Q e o d b u)
    (rate : BGeRate Q e o v u F) : BGeRate Q e o a b F := by
  obtain ⟨R,src,thin,scaled⟩ := rate
  obtain ⟨S,out,res⟩ := bge_residual w data (.inl ha) (.inl hb)
  refine ⟨S,out,(bsl_scale w out src (.inl hd) nd ?_).mp thin,res⟩
  intro n s r hn nn ns nr
  obtain ⟨x,nx⟩ := data.1 n hn nn
  obtain ⟨y,byx,_⟩ := am_total w (cd_axis w hb) x
  obtain ⟨z,dy,_⟩ := am_total w (cd_axis w hd) y
  obtain ⟨p,ds,_⟩ := am_total w (cd_axis w hd) s
  have left := ag_distrib w (res n x s y hn nn nx ns byx) ds da dy
  have right := scaled n x r z hn nn nx nr (am_compose w db byx dy)
  exact am_move w ds am_refl am_refl
    ((an_group w).cancel (an_swap w left) (an_swap w right) am_refl)

/-- Compare an arbitrary presentation of the first rate with the
    first member of the pair. Multiplying the cross products by the
    two scan factors transfers that presentation to the next pass. -/
theorem bsr_step (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (ht : rc_count Q e o t) (hm : rc_count Q e o m)
    (pair : BGePair Q e o t m G) (ha : rc_count Q e o a) (hb : rc_count Q e o b)
    (rate : BGeRead Q e o (BFsInside Q e o t) G a b)
    (ta : am_mul Q e o t a v) (mb : am_mul Q e o m b u) :
    BGeRead Q e o (BFsInside Q e o t) (BODiv Q e o G) v u := by
  obtain ⟨c,d,x,y,hc,_,hd,nd,tc,md,first,next⟩ := pair
  have old := bo_repeat_data w (bfs_keep w data (bfs_inside w ht))
  have out := bo_repeat_data w (bfs_keep w (bo_repeat_data w data) (bfs_inside w ht))
  obtain ⟨p,hp,ad⟩ := cd_mul w ha hd
  obtain ⟨q,_,bc⟩ := cd_mul w hb hc
  have pq := bge_rigid w ha hb hc hd old rate first ad bc
  obtain ⟨r,hr,bd⟩ := cd_mul w hb hd
  obtain ⟨s,_,tp⟩ := cd_mul w ht hp
  obtain ⟨z,_,mr⟩ := cd_mul w hm hr
  have dv := packet_commute w ta (aq_comm w ad (cd_axis w hd)) tp
  have du := packet_commute w mb (aq_comm w bd (cd_axis w hd)) mr
  have bx := packet_commute w tc bc (am_move w tp am_refl pq am_refl)
  have bym := packet_commute w md bd mr
  exact bsr_unscale w out (count_mul w ht ha ta) (count_mul w hm hb mb) hd nd dv du
    (bge_scale w (count_mul w hm hd md) hb bx bym next)

/-- The same starting reading supplies every depth on this support.
    Both scan factors are raised to the depth of the given pass. -/
theorem bsr_rate (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (scan : BOScan Q e o (BSpRough Q e o t (BAOnes Q e)) o t m)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b)
    (rate : BGeRead Q e o (BFsInside Q e o t) (BUCoeff Q e o A B h) a b)
    (tx : rpow_at Q e o t i x) (my : rpow_at Q e o m i y)
    (xa : am_mul Q e o x a v) (yb : am_mul Q e o y b u) :
    BGeRead Q e o (BFsInside Q e o t) G v u := by
  have hm := (bge_scan w ht nt scan).1
  have src := (bu_reading w hA hB mask).1
  refine (path (fun j H => BORepeat Q e o (BUCoeff Q e o A B h) j H ∧
    ∀ p q r s, rpow_at Q e o t j p → rpow_at Q e o m j q →
      am_mul Q e o p a r → am_mul Q e o q b s →
        BGeRead Q e o (BFsInside Q e o t) H r s) ?_ ?_).2 x y v u tx my xa yb
  · intro j jo
    refine ⟨bo_begin jo,?_⟩
    intro p q r s tp mq pa qb
    have pe := (rpow_zero_iff w (cd_axis w ht) jo).mp tp
    have qe := (rpow_zero_iff w (cd_axis w hm) jo).mp mq
    exact bge_scale w hb (count_one w) (am_move w pa pe am_refl am_refl)
      (am_move w qb qe am_refl am_refl) rate
  rintro j k H ⟨prev,ih⟩ jk
  refine ⟨bo_more prev jk,?_⟩
  intro p q r s tp mq pa qb
  obtain ⟨hj,data⟩ := bo_layer w src prev
  obtain ⟨l,_,tl,_⟩ := rpow_total w (cd_axis w ht) hj
  obtain ⟨n,_,mn,_⟩ := rpow_total w (cd_axis w hm) hj
  obtain ⟨c,hc,la⟩ := cd_mul w (bmo_count w ht tl) ha
  obtain ⟨d,hd,nb⟩ := cd_mul w (bmo_count w hm mn) hb
  exact bsr_step w data ht hm (bge_supply w hA hB mask prev ht nt scan) hc hd
    (ih l n c d tl mn la nb) (bhc_assoc w (bge_power w ht jk tl tp) la pa)
    (bhc_assoc w (bge_power w hm jk mn mq) nb qb)

#print axioms bsr_unscale
#print axioms bsr_step
#print axioms bsr_rate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
