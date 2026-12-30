import OPFiveDescent

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- For a divisor g missed by five, reduce to a positive predecessor
    b = gv also missed by five. Descent gives v² congruent to one,
    so g agrees with bv and has class one or four. -/
theorem op_five_class (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e q)
    (hg : rc_count Q e o g) (ng : ¬ SameRow Q g o) (miss : ¬ CountDvd Q e o q g)
    (hx : rc_count Q e o x) (xe : IntrinsicSum Q x e z) (xz : am_mul Q e o x z a)
    (hs : rc_count Q e o s) (se : IntrinsicSum Q s e a) (gs : CountDvd Q e o g s) :
    CongruentCount Q e o q g e ∨ CongruentCount Q e o q g l := by
  have hq := op_five_prime w two three four five
  have hl := rc_succ (rc_succ (rc_succ (count_one w) two) three) four
  obtain ⟨u,_,ll⟩ := cd_mul w hl hl
  have ue := op_negate_mul w hq hl hl five five (cd_self w hq.1) (cd_self w hq.1) ll
  refine row_count_descent w (fun g => ∀ x z a s, (¬ SameRow Q g o) → (¬ CountDvd Q e o q g) →
    rc_count Q e o x → IntrinsicSum Q x e z → am_mul Q e o x z a →
    rc_count Q e o s → IntrinsicSum Q s e a → CountDvd Q e o g s →
    CongruentCount Q e o q g e ∨ CongruentCount Q e o q g l)
    ?_ hg x z a s ng miss hx xe xz hs se gs
  intro g hg ih x z a s ng miss hx xe xz hs se gs
  rcases hs_row_cases w g e with ge|ne
  · exact .inl (residue_of_row w hq.1 hq.2.1 hg ge)
  obtain ⟨y,i,r,b,hy,yi,ig,yr,hb,nb,be,⟨v,hv,gv⟩,free⟩ :=
    op_five_reduce w two three four five hg ng ne miss hx xe xz hs se gs
  have drop : Smaller Q e o v g := by
    apply (op_bound w hg hv).resolve_left
    intro le
    obtain ⟨p,_,gy⟩ := cd_mul w hg hy
    have rp := op_within_mul w hy ig yr (aq_comm w gy (cd_axis w hy))
    have yv := within_trans w (show Within Q e o y i from ⟨e,count_one w,yi⟩) (within_trans w ig le)
    exact read_no_back w ⟨e,count_one w,am_one_live w,be⟩
      (within_trans w rp (op_within_mul w hg yv gy gv))
  have vg := aq_comm w gv (cd_axis w hv)
  have nv : ¬ SameRow Q v o := fun vo => nb ((am_zero w gv).mpr (.inr vo))
  have absent : ¬ CountDvd Q e o q v := fun qv => free (cd_trans w qv ⟨g,hg,vg⟩)
  have sign := ih v hv drop y i r b nv absent hy yi yr hb be ⟨g,hg,vg⟩
  obtain ⟨m,hm,vv⟩ := cd_mul w hv hv
  have me : CongruentCount Q e o q m e := by
    rcases sign with ve|vl
    · exact residue_mul w hq.1 hq.2.1 ve ve vv am_one_left
    exact residue_trans w hq.1 (residue_mul w hq.1 hq.2.1 vl vl vv ll) ue
  obtain ⟨n,_,bv⟩ := cd_mul w hb hv
  have mg := aq_comm w (op_reassociate w gv vv bv) (cd_axis w hm)
  have gn := residue_symm (residue_mul_right w hq.1 hq.2.1 me hg mg am_one_left)
  rcases (op_five_value w two three four five hy yi yr hb be).1 with unit|last|qb
  · have gv' := residue_trans w hq.1 gn (residue_mul_right w hq.1 hq.2.1 unit hv bv am_one_left)
    rcases sign with ve|vl
    · exact .inl (residue_trans w hq.1 gv' ve)
    exact .inr (residue_trans w hq.1 gv' vl)
  · rcases sign with ve|vl
    · exact .inr (residue_trans w hq.1 gn
        (residue_mul w hq.1 hq.2.1 last ve bv (am_one_right w (cd_axis w hl))))
    exact .inl (residue_trans w hq.1 gn
      (residue_trans w hq.1 (residue_mul w hq.1 hq.2.1 last vl bv ll) ue))
  exact (free qb).elim

#print axioms op_five_class
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
