import BXwFinite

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

/-- The center is recorded with its given sign. Use its opposite on
    every secant and allow any names for the same two center rows. -/
theorem bxw_center (w : rw_marked Q e o f M D P)
    (hq : rc_count Q e o q) (aq : Box Q e o A q) (bq : Box Q e o B q)
    (sq : Within Q e o s q) (hp : CountPrime Q e o p) (wide : BCeWide Q e o q p)
    (tally : BCeTally Q e o A B p (BCeGate Q e o d q) k)
    (pt : BUPoint Q e o A B x c) :
    ∃ r, rc_count Q e o r ∧ BCeIn Q e o r x c ∧
      ∀ u v, SameRow Q u x → SameRow Q v c → ∀ y, IntrinsicSum Q y v o →
      ∀ z t, BCuSide Q e o A B u y (fun a b => BUPoint Q e o A B a b ∧
        BCeGate Q e o d s a b ∧ ¬ SameRow Q u a) z t → BCeIn Q e o r z t := by
  have grp := an_group w
  obtain ⟨g,cg⟩ := grp.reversible.onto c o
  obtain ⟨i,hi,center⟩ := bce_clear w pt.1 pt.2.1
  obtain ⟨j,hj,side⟩ := bxw_finite w hq aq bq hp wide (bcu_reverse w pt cg) tally
  obtain ⟨r,ij⟩ := grp.reversible.toProbeSum.total i j
  refine ⟨r,count_add w hi hj ij,bce_extend w ⟨j,hj,ij⟩ center,?_⟩
  rintro u v ux vc y yv z t ⟨a,b,l,n,m,h,⟨_,gate,ne⟩,chord,zl,tn⟩
  have yg := grp.cancel (an_swap w ((ag_rows w am_refl vc am_refl).mp yv)) cg am_refl
  have next : BCuChord Q e o A B x g a b l n m h := by
    obtain ⟨_,other,last,rm,rh,uy,ab,ln,k,j,ua,kl,mm⟩ := chord
    exact ⟨bcu_reverse w pt cg,other,last,rm,rh,
      bcu_at_move w uy am_refl am_refl ux yg,ab,ln,k,j,
      (ag_rows w ux am_refl am_refl).mp ua,kl,mm⟩
  have inside := side a b l n m h ⟨bce_extend w sq gate.1,gate.2⟩
    (fun xa => ne (am_trans ux xa)) next
  exact bce_extend w ⟨i,hi,an_swap w ij⟩ (bce_move w inside (am_rev zl) (am_rev tn))

/-- Fix the signed centers and the input radius. One output box then
    covers the centers and all eligible third points, before selecting
    any list of inputs or any grid on which to read the output. -/
theorem bxw_bound (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (prime : CountPrime Q e o d)
    (reps : BVList Q e o A B k I) (hs : rc_count Q e o s) :
    ∃ r, rc_count Q e o r ∧ Box Q e o A r ∧ Box Q e o B r ∧ Within Q e o s r ∧
      (∀ u v, I u v → BCeIn Q e o r u v) ∧
      ∀ u v, I u v → ∀ y, IntrinsicSum Q y v o → ∀ z t,
        BCuSide Q e o A B u y (fun a b => BUPoint Q e o A B a b ∧
          BCeGate Q e o d s a b ∧ ¬ SameRow Q u a) z t → BCeIn Q e o r z t := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨a,ha,aa⟩ := bce_box w hA
  obtain ⟨b,hb,bb⟩ := bce_box w hB
  obtain ⟨c,ab⟩ := plus a b
  obtain ⟨q,cs⟩ := plus c s
  have hc := count_add w ha hb ab
  have hq := count_add w hc hs cs
  have cq : Within Q e o c q := ⟨s,hs,cs⟩
  have sq : Within Q e o s q := ⟨c,hc,an_swap w cs⟩
  have aq := be_extent w (within_trans w ⟨b,hb,ab⟩ cq) aa
  have bq := be_extent w (within_trans w ⟨a,ha,an_swap w ab⟩ cq) bb
  obtain ⟨_,common⟩ := bce_common w hq aq bq mask nh prime
  obtain ⟨p,hp,ph,wide⟩ := bce_prime w ((bu_mask w hA hB).2 h mask).1 nh hq
  have tally := (common.2 p hp ph wide).1
  refine reps (fun _ F => ∃ r, rc_count Q e o r ∧ Box Q e o A r ∧ Box Q e o B r ∧
      Within Q e o s r ∧ (∀ u v, F u v → BCeIn Q e o r u v) ∧
      ∀ u v, F u v → ∀ y, IntrinsicSum Q y v o → ∀ z t,
        BCuSide Q e o A B u y (fun a b => BUPoint Q e o A B a b ∧
          BCeGate Q e o d s a b ∧ ¬ SameRow Q u a) z t → BCeIn Q e o r z t)
    (fun _ _ => ⟨q,hq,aq,bq,sq,fun _ _ bad => bad.elim,fun _ _ bad => bad.elim⟩) ?_
  rintro _ _ _ x y ⟨i,hi,ai,bi,si,centers,prior⟩ _ pt _
  obtain ⟨j,hj,center,side⟩ := bxw_center w hq aq bq sq hp wide tally pt
  obtain ⟨r,ij⟩ := plus i j
  have ir : Within Q e o i r := ⟨j,hj,ij⟩
  have jr : Within Q e o j r := ⟨i,hi,an_swap w ij⟩
  refine ⟨r,count_add w hi hj ij,be_extent w ir ai,be_extent w ir bi,
    within_trans w si ir,?_,?_⟩
  · rintro u v (uv|⟨ux,vy⟩)
    · exact bce_extend w ir (centers u v uv)
    exact bce_extend w jr (bce_move w center (am_rev ux) (am_rev vy))
  rintro u v (uv|⟨ux,vy⟩) g gv z t hit
  · exact bce_extend w ir (prior u v uv g gv z t hit)
  exact bce_extend w jr (side u v ux vy g gv z t hit)

#print axioms bxw_center
#print axioms bxw_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
