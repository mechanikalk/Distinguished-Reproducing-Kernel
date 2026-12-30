import BZaLine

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

/-- The ordinate indicator at the original whole label. -/
def BZaOrbitMark (Q : X → X → Prop) (e o p t y a : X) : Prop :=
  (BCvRoot Q e o p y t ∧ SameRow Q a e) ∨ (¬ BCvRoot Q e o p y t ∧ SameRow Q a o)

theorem bza_orbit_mark (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (ht : Whole Q e o t) : BYzData Q e o (BZaOrbitMark Q e o p t) := by
  refine bza_perm_gate (C:=fun y => BCvRoot Q e o p y t) (byz_const w (.inl (count_one w)))
    ?_ (fun y z hit yz => (bcv_root w hp).2.2 y z t t hit yz am_refl)
  intro y hy
  obtain ⟨r,hr,yy⟩ := cd_mul w hy hy
  obtain ⟨z,tz⟩ := (an_group w).reversible.onto t r
  rcases bcv_decide w hp (bpo_diff w (.inl hr) ht (an_swap w tz)) with hit|miss
  · exact .inl ⟨r,yy,z,tz,hit⟩
  refine .inr ?_
  rintro ⟨s,ys,st⟩
  have rt := bcv_at_move w st (am_congr w ys yy am_refl am_refl) am_refl
  exact miss (bv_blank w (bv_diff w hp (bv_equal w hp am_refl) rt tz
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) t).2))

theorem bza_orbit_marks (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (root : BYzRoot Q e o p o t r) : BYzSum Q e o p (BZaOrbitMark Q e o p t) r := by
  obtain ⟨C,_,row,scan⟩ := root
  have ot := ((an_group w).reversible.toProbeSum.zero (ra_origin w) t).1
  refine scan (fun n s _ => Within Q e o n p → BYzSum Q e o n (BZaOrbitMark Q e o p t) s)
    (fun _ _ _ no so _ _ => byz_start no so) ?_ (bo_inside w)
  intro x y i _ j _ hx prev xy step yp
  have old := prev (within_trans w ⟨e,count_one w,xy⟩ yp)
  have test := row y x hx (bh_up w ⟨e,count_one w,am_one_live w,xy⟩ yp) xy
  rcases step with ⟨yes,ij,_⟩|⟨no,ij,_⟩
  · obtain ⟨a,oa,xa⟩ := test.mp yes
    have xt := (bcv_root w hp).2.2 x x a t xa am_refl ((an_group w).single oa ot)
    exact byz_next w hx xy old (.inl ⟨xt,am_refl⟩) ij
  exact byz_next w hx xy old (b:=o)
    (.inr ⟨fun hit => no (test.mpr ⟨t,ot,hit⟩),am_refl⟩) ((rc_add_zero w am_refl).mpr ij)

/-- Multiplication by v carries the solutions at A to those at v²A.
    For the converse cancel v² on the gap of the two labels. -/
theorem bza_orbit_roots (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hA : Whole Q e o A) (hv : rc_count Q e o v) (nv : ¬ BVNull Q e o p v)
    (vv : am_mul Q e o v v t) (ta : am_mul Q e o t A B)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (vx : am_mul Q e o v x z) (zy : BVAt Q e o p z y) :
    BCvRoot Q e o p x A ↔ BCvRoot Q e o p y B := by
  obtain ⟨i,hi,xx⟩ := cd_mul w hx hx
  obtain ⟨j,_,yy⟩ := cd_mul w hy hy
  obtain ⟨r,_,zz⟩ := cd_mul w (count_mul w hv hx vx) (count_mul w hv hx vx)
  have ti := aq_quad w vx vx vv xx zz
  have rj := bv_mul w hp (.inl hy) (.inl hy) zy zy zz yy
  have ht := count_mul w hv hv vv
  constructor
  · rintro ⟨l,xl,la⟩
    have ia := bcv_at_move w la (am_congr w xl xx am_refl am_refl) am_refl
    exact ⟨j,yy,byz_sq_chain w hp (byz_sq_rev w hp rj)
      (bv_mul w hp (.inl ht) hA (bv_equal w hp am_refl) ia ti ta)⟩
  rintro ⟨l,yl,lb⟩
  have rb := byz_sq_chain w hp rj (bcv_at_move w lb (am_congr w yl yy am_refl am_refl) am_refl)
  obtain ⟨k,ak⟩ := (an_group w).reversible.onto A i
  have hk := bpo_diff w (.inl hi) hA (an_swap w ak)
  obtain ⟨m,tk,_⟩ := am_total w (cd_axis w ht) k
  have bm := ag_distrib w ak ta tk ti
  have null := bv_blank w (bv_diff w hp (bv_equal w hp am_refl) rb bm
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) B).2)
  have nt : ¬ BVNull Q e o p t :=
    fun hit => (bcv_null_factors w hp (.inl hv) (.inl hv) vv hit).elim nv nv
  exact ⟨i,xx,k,ak,(bcv_null_factors w hp (.inl ht) hk tk null).resolve_left nt⟩

theorem bza_orbit_sign (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hA : Whole Q e o A) (hv : rc_count Q e o v) (nv : ¬ BVNull Q e o p v)
    (vv : am_mul Q e o v v t) (ta : am_mul Q e o t A B)
    (first : BZaSign Q e o p A a) (last : BZaSign Q e o p B b) : SameRow Q a b := by
  obtain ⟨i,root,ia⟩ := first
  obtain ⟨j,other,jb⟩ := last
  have hB := whole_mul w (.inl (count_mul w hv hv vv)) hA ta
  have ij : SameRow Q i j := by
    refine bza_perm w hp (.inl (rc_null am_refl)) (.inl hv) nv (bza_orbit_mark w hp hA)
      (bza_orbit_mark w hp hB) ?_ (bza_orbit_marks w hp root) (bza_orbit_marks w hp other)
    intro x y l m z r hx _ hy _ vx oz ry left right
    have zr := (rc_add_zero w am_refl).mp (an_swap w oz)
    have eq := bza_orbit_roots w hp hA hv nv vv ta hx hy vx
      (bcv_at_move w ry (am_rev zr) am_refl)
    rcases left with ⟨hit,le⟩|⟨miss,lo⟩
    · exact am_trans le (am_rev (right.resolve_right (fun no => no.1 (eq.mp hit))).2)
    exact am_trans lo (am_rev (right.resolve_left (fun yes => miss (eq.mpr yes.1))).2)
  exact (an_group w).cancel ((ag_rows w ij am_refl am_refl).mp ia) jb am_refl

#print axioms BZaOrbitMark
#print axioms bza_orbit_mark
#print axioms bza_orbit_marks
#print axioms bza_orbit_roots
#print axioms bza_orbit_sign
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
