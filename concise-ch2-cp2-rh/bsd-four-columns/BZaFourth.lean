import BZaFourthBase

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

/-- Every part of a single square row has at most two entries. -/
theorem bza_four_block (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (two : IntrinsicSum Q e e u) (ht : Whole Q e o t)
    (read : CountRead Q e o C p a b)
    (sub : ∀ i, BQSeen Q e o C p i → BZaFourthRow Q e o p t i) :
    Within Q e o a u := by
  have grp := an_group w
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨_,V,_,row,all⟩ := byz_root_exists w hp (.inl (rc_null am_refl)) ht
  have roots : BCvRow Q e o p V (fun y => BCvRoot Q e o p y t) := by
    intro i y hy yp yi
    have hit := row i y hy yp yi
    refine ⟨?_,fun yt => hit.mpr ⟨t,(zero t).1,yt⟩⟩
    intro yes
    obtain ⟨s,os,ys⟩ := hit.mp yes
    exact (bcv_root w hp).2.2 y y s t ys am_refl (grp.single os (zero t).1)
  refine within_trans w (bcv_inject (R:=SameRow Q) w read all ?_ ?_)
    (bcv_two w hp ht roots all two)
  · intro i seen
    obtain ⟨x,xi,xt⟩ := sub i seen
    have hx := byz_before w seen.1 seen.2.1 xi
    have xp := bh_up w ⟨e,count_one w,am_one_live w,xi⟩ seen.2.2.1
    exact ⟨i,seen.1,seen.2.1,seen.2.2.1,fun j ij =>
      (roots j x hx xp ((ag_rows w am_refl am_refl ij).mp xi)).mpr xt,am_refl⟩
  exact fun _ _ _ _ _ _ ix jy xy => am_trans ix (am_trans xy (am_rev jy))

/-- Cancelling the translation and the live scale leaves at most
    two possible square labels. Each has at most two antecedents. -/
theorem bza_four (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (_hd : Whole Q e o d) (ha : Whole Q e o a) (non : ¬ BVNull Q e o p a)
    (two : IntrinsicSum Q e e u) (four : IntrinsicSum Q u u v)
    (_hc : rc_count Q e o c) (_cp : Smaller Q e o c p)
    (col : BCvRow Q e o p C (fun t => BZaFourth Q e o p d a t c))
    (read : CountRead Q e o C p x b) : Within Q e o x v := by
  rcases bt_pick w read with xo|⟨i,hi,ni,ip,ci⟩
  · have hu := rc_succ (count_one w) two
    exact ⟨v,count_add w hu hu four,an_swap w ((rc_add_zero w xo).mpr am_refl)⟩
  have grp := an_group w
  obtain ⟨t,ht,ti⟩ := (rc_cases hi).resolve_left ni
  have tp := bh_up w ⟨e,count_one w,am_one_live w,ti⟩ ip
  obtain ⟨s,_,_,_,tt,ss,aq,dr,jc⟩ := (col i t ht tp ti).mp ci
  have hs : Whole Q e o s := .inl (count_mul w ht ht tt)
  obtain ⟨n,sn⟩ := grp.reversible.onto s o
  have hn := whole_neg w hs sn
  obtain ⟨l,_,k,_,left,right,lk⟩ := bqp_partition (U:=BZaFourthRow Q e o p s)
    w (fun _ seen => bza_four_decide w hp hs seen.1 seen.2.1) read
  have first := bza_four_block w hp two hs left (fun _ seen => seen.2.2.2.2)
  refine (bqp_join w lk four first (bza_four_block w hp two hn right ?_)).1
  rintro h ⟨hh,nh,hp',ch,miss⟩
  obtain ⟨y,hy,yh⟩ := (rc_cases hh).resolve_left nh
  have yp := bh_up w ⟨e,count_one w,am_one_live w,yh⟩ hp'
  obtain ⟨z,_,_,_,yy,zz,aq',dr',jc'⟩ := (col h y hy yp yh).mp ch
  obtain ⟨_,dw⟩ := grp.reversible.onto d c
  have rw := bv_diff w hp (bv_equal w hp am_refl) jc dr dw
  have rw' := bv_diff w hp (bv_equal w hp am_refl) jc' dr' dw
  have zn := (byz_six_sign w hp ha non hs (.inl (count_mul w hy hy yy)) ss zz aq aq'
    rw rw' sn).resolve_left (fun zs => miss ⟨y,yh,z,yy,zs⟩)
  exact ⟨y,yh,z,yy,zn⟩

#print axioms bza_four_block
#print axioms bza_four

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
