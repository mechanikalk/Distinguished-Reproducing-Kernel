import BQrPrime
import BQrSingle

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

/-- A nonzero term in the original divisor scan supplies a fresh
    prime dividing n. This remains true for signed products. -/
theorem bqr_live (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (rr : am_mul Q e o r r z) (cover : BACovers Q e o r t)
    (nn : ¬ SameRow Q n o) (nz : Within Q e o n z)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (term : BLTerm Q e o H (BFsKeep Q o (BQrOuter Q e o t) G) d n x)
    (nx : ¬ SameRow Q x o) :
    CountPrime Q e o d ∧ ¬ CountDvd Q e o d t ∧ CountDvd Q e o d n := by
  obtain ⟨a,b,da,nb,ab⟩ := term
  have hit := (da.resolve_right (fun u => nx ((am_zero w ab).mpr (.inl u.2)))).1
  obtain ⟨m,hm,dm,_⟩ := nb.resolve_right (fun u => nx ((am_zero w ab).mpr (.inr u.2)))
  have dn : CountDvd Q e o d n := ⟨m,hm,dm⟩
  have hp := bqr_prime w hr rr cover hd nd (within_trans w (divisor_within w hd nn dn) nz) hit
  exact ⟨hp,hit.1 d hp (cd_self w hd),dn⟩

/-- Every complementary entry through the returned square comes from
    exactly one spacing. Its cofactor lies in the retained part. -/
theorem bqr_term (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (fac : BBFactors Q e o G)
    (hr : rc_count Q e o r) (rr : am_mul Q e o r r z)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) (cover : BACovers Q e o r t)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (nz : Within Q e o n z)
    (outside : BFsKeep Q o (fun d => ¬ BFsInside Q e o t d) G n x)
    (pass : BDsPass Q e o G (BFsKeep Q o (BQrOuter Q e o t) G) n y) :
    SameRow Q x y := by
  have right := bfs_keep w data (bqr_test w ht nt)
  rcases (bfs_inside w ht).1 n hn nn with yes|no
  · have xo := (outside.resolve_left (fun bad => bad.1 yes)).2
    refine am_trans xo (am_rev (bk_zero w ?_ pass))
    intro d u hd nd du
    refine (hs_row_cases w u o).resolve_right ?_
    intro nu
    obtain ⟨hp,miss,dn⟩ := bqr_live w hr rr cover nn nz hd nd du nu
    exact miss (yes d hp dn)
  have gx := (outside.resolve_right (fun bad => bad.1 no)).2
  obtain ⟨p,hp,pt,pn⟩ := bqr_factor w ht hn nn no
  have bound := divisor_within w hp.1 nn pn
  refine bqr_single w (bl_cols w data right hn nn) hp.1 hp.2.1 bound ?_ ?_ pass
  · obtain ⟨m,hm,pm⟩ := pn
    obtain ⟨_,miss⟩ := bqr_inner w hr rr cover hn nn nz hp pt hm pm
    obtain ⟨a,pa⟩ := data.1 p hp.1 hp.2.1
    obtain ⟨b,mb⟩ := data.1 m hm (fun mo => nn ((am_zero w pm).mpr (.inr mo)))
    exact ⟨a,b,.inl ⟨bqr_fresh w hp pt,pa⟩,.inl ⟨m,hm,pm,mb⟩,
      fac p e p m n a b x hp (rpow_one w (cd_axis w hp.1)) hm miss pm pa mb gx⟩
  intro q u hq nq _ diff qu
  refine (hs_row_cases w u o).resolve_right ?_
  intro nu
  obtain ⟨prime,qt,qn⟩ := bqr_live w hr rr cover nn nz hq nq qu nu
  exact diff (bqr_unique w hr rr cover hn nn nz hp pt pn prime qt qn)

#print axioms bqr_live
#print axioms bqr_term
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
