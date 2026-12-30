import BSzAdjacent
import BSzRest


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

/-- With q omitted, every other fresh prime p gives F(p) + i² at
    p q^i. One i counts the possible insertion positions of p. The
    other is the full preceding scan at the repeated prime power. -/
theorem bsz_square (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F) (one : F e e) (fac : BBFactors Q e o F)
    (hq : CountPrime Q e o q) (blank : F q o)
    (hp : CountPrime Q e o p) (diff : ¬ SameRow Q q p) (pa : F p a)
    (path : BInStack Q e o F s G) (pow : rpow_at Q e o q s m)
    (pm : am_mul Q e o p m n) (ss : am_mul Q e o s s d) (hit : G n x) :
    IntrinsicSum Q a d x := by
  refine (path (fun i H => BInStack Q e o F i H ∧
    ∀ t b r z, rpow_at Q e o q i t → am_mul Q e o p t b → am_mul Q e o i i r →
      H b z → IntrinsicSum Q a r z) ?_ ?_).2 m n d x pow pm ss hit
  · intro i io
    refine ⟨bin_begin io,?_⟩
    intro t b r z it pt ii bz
    have te := (rpow_zero_iff w (cd_axis w hq.1) io).mp it
    have pb := am_congr w (am_one_right w (cd_axis w hp.1)) pt am_refl (am_rev te)
    exact (rc_add_zero w ((am_zero w ii).mpr (.inl io))).mpr
      (src.2.2 p b a z hp.1 hp.2.1 pb pa bz)
  rintro i j H ⟨prev,_⟩ ij
  have next := bin_more prev ij
  refine ⟨next,?_⟩
  intro t b r z jt pt jj bz
  obtain ⟨hi,data⟩ := bin_layer w src prev
  obtain ⟨u,_,iu,_⟩ := rpow_total w (cd_axis w hq.1) hi
  have hu := (tally_input w ((multiplicity_power w hq iu q).1 am_refl)).1
  obtain ⟨v,_,qu⟩ := cd_mul w hq.1 hu
  have ut := am_move w qu am_refl am_refl (rpow_unique w (rpow_succ iu ij qu) jt)
  obtain ⟨ht,nt⟩ := tally_input w ((multiplicity_power w hq jt q).1 am_refl)
  obtain ⟨l,tl⟩ := data.1 t ht nt
  have li := am_rev ((rc_add_zero w am_refl).mp
    (an_swap w (bsz_adjacent w src one hq blank prev iu ut tl)))
  obtain ⟨c,tc⟩ := (bin_data w data).1 t ht nt
  obtain ⟨k,tk⟩ := (bo_repeat_data w data).1 t ht nt
  obtain ⟨g,jg,last⟩ := bin_powers w src one hq next
  obtain ⟨hg,ng⟩ := tally_input w ((multiplicity_power w hq jg q).1 am_refl)
  obtain ⟨y,gy⟩ := (bin_data w data).1 g hg ng
  have ce := am_trans ((bin_data w data).2.2 t g c y ht nt (rpow_unique w jt jg) tc gy)
    (last.1 y gy)
  have kj := (an_group w).single
    ((ag_rows w li ce am_refl).mp (bin_add w data ht nt tl tc tk)) ij
  have miss : ¬ CountDvd Q e o p t := fun dvd =>
    (multiplicity_support w hp ((multiplicity_power w hq jt p).2 diff)).mp dvd am_refl
  obtain ⟨A',B',ac,jk,ab⟩ := bin_edge w src fac hp pa prev ij t b c k z ht miss pt tc tk bz
  exact (ag_rows w (am_congr w ac (am_one_right w (ad_axis w ac)) am_refl ce)
    (am_congr w jk jj am_refl kj) am_refl).mp ab

/-- The index p m escapes the cut whenever the unsigned multiplicity
    at m is nonzero. The entire jump survives in the remaining total. -/
theorem bsz_escape (w : rw_marked Q e o f M D P)
    (stack : BInStack Q e o (BAOnes Q e) s W) (out : BOData Q e o G)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) (mx : W m x) (nx : ¬ SameRow Q x o)
    (hp : CountPrime Q e o p) (pm : am_mul Q e o p m n) (ny : G n y) :
    ¬ BSzStop Q e o W n ∧ BInJump Q e o (BSzRest Q e o W G) n y := by
  have data := (bin_layer w (ba_ones w) stack).2
  have hn := count_mul w hp.1 hm pm
  have nn := aq_live w pm hp.2.1 nm
  have ne := fun eq => hp.2.2.1 (factor_one w hp.1 hm (am_move w pm am_refl am_refl eq)).1
  have mp := aq_comm w pm (cd_axis w hm)
  have more : ¬ BSzStop Q e o W n := fun stop => nx
    (bsz_zero w data (bsz_pos w stack) stop hm nm ⟨p,hp.1,mp⟩ (cd_drop w hm hp.1 nn mp hp.2.2.1) mx)
  exact ⟨more,bin_jump w (bsz_rest w data out) hn nn ne
    ⟨o,y,.inr ⟨more,am_refl⟩,ny,((an_group w).reversible.toProbeSum.zero (ra_origin w) y).1⟩⟩

#print axioms bsz_square
#print axioms bsz_escape
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
