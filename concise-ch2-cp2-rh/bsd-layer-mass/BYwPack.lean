import BYwHalf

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

/-- Pack only disjoint sources from the one progression. The charge
    and the retained magnitude are each added in the original scan. -/
theorem byw_pack (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (hq : CountPrime Q e o q)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) (qt : ¬ CountDvd Q e o q t)
    (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o) (ts : CountDvd Q e o t s)
    (hr : rc_count Q e o r) (hE : rc_count Q e o E) (nE : ¬ SameRow Q E o)
    (sr : am_mul Q e o s r u) (rr : am_mul Q e o r r v) (hn : rc_count Q e o n)
    (hJ : rc_count Q e o J) (hk : rc_count Q e o k)
    (two : IntrinsicSum Q e e β) (four : am_mul Q e o β β γ)
    (Er : am_mul Q e o E r x) (br : am_mul Q e o β r y)
    (read : BOScan Q e o (BYwLine Q e o J k E u s) o r z)
    (cz : am_mul Q e o γ z δ) (cheap : Within Q e o δ x)
    (blocks : ∀ m a b, rc_count Q e o m → ¬ SameRow Q m o → Within Q e o m u →
      BSpAvoid Q e o s m → BYwDebt Q e o J k E u m a → IntrinsicSum Q a a b →
      Within Q e o b E → ∃ H c, BYqPart Q e o F (BYqImage Q e o q m) H ∧
        BOScan Q e o H o n c ∧ Within Q e o r c) :
    (∀ a b, BOScan Q e o (BSmSize Q e o F) o n a → IntrinsicSum Q a a b → Within Q e o v b) ∧
    (∀ a b, BOScan Q e o (BSmSize Q e o (BSpRough Q e o t F)) o n a →
      IntrinsicSum Q a a b → Within Q e o v b) := by
  have hx := count_mul w hE hr Er
  have hy := count_mul w (rc_succ (count_one w) two) hr br
  let carrier := fun d i => ∃ m, rc_count Q e o m ∧ Within Q e o m d ∧
    BSpAvoid Q e o s m ∧ BYqImage Q e o q m i
  have build : ∃ H a, BYqPart Q e o F (carrier u) H ∧ BOScan Q e o H o n a ∧
      BYwPaid Q e o E x y r a z := by
    refine read (fun j f' => Within Q e o j r → ∀ d, am_mul Q e o s j d →
      ∃ H a, BYqPart Q e o F (carrier d) H ∧ BOScan Q e o H o n a ∧
        BYwPaid Q e o E x y j a f') ?_ ?_ (bo_inside w) u sr
    · intro j l jo lo _ d _
      obtain ⟨H,a,part,scan⟩ := byw_empty w hn F (carrier d)
      obtain ⟨b,_,xj⟩ := cd_mul w hx (rc_null jo)
      obtain ⟨c,hc,Ea⟩ := cd_mul w hE (byq_count w part scan)
      obtain ⟨p,hp,yl⟩ := cd_mul w hy (rc_null lo)
      obtain ⟨g,cp⟩ := (an_group w).reversible.toProbeSum.total c p
      have bo := (am_zero w xj).mpr (.inr jo)
      exact ⟨H,a,part,scan,b,c,p,g,xj,Ea,yl,cp,g,count_add w hc hp cp,
        an_swap w ((rc_add_zero w bo).mpr am_refl)⟩
    intro j i f' g hj prev ji step ir d si
    obtain ⟨_,l,line,add⟩ := step.resolve_right (fun miss => miss.1 (cd_zero w (rc_succ hj ji) am_refl))
    have hl := byw_line_count w hJ hk hE hs line
    obtain ⟨j',b,m,_,ji',sj',bm,debt⟩ := line
    have sj := am_move w sj' am_refl (rc_injective w ji' ji am_refl) am_refl
    have hb := count_mul w hs hj sj
    obtain ⟨G,a,left,src,paid⟩ := prev (within_trans w ⟨e,count_one w,ji⟩ ir) b sj
    have hm := rc_succ hb bm
    have avoid : BSpAvoid Q e o s m := fun p hp pm ps => bp_odd_one w hp (bhc_signed
      (cd_diff w hp.1 (count_one w) (cd_trans w ps ⟨j,hj,sj⟩) pm bm))
    have bs := ag_distrib w ji sj (am_one_right w (cd_axis w hs)) si
    have md := bds_harmonic_add w (bo_inside w) (be_pos w hs ns) bm bs
    obtain ⟨H,c,right,dst,pay⟩ := byw_single (G := F) (C := BYqImage Q e o q m)
      w hE hr hn two Er br hl (fun _ => blocks m l _ hm (roc_live w hb bm)
        (within_trans w md (be_mono w hs ir si sr)) avoid debt)
    have apart : ∀ i, carrier b i → BYqImage Q e o q m i → False := by
      rintro i ⟨l,hl,⟨z,hz,lz⟩,_,li⟩ mi
      have lm := byq_image_unique w hl hm li mi
      exact read_no_back w ⟨e,count_one w,am_one_live w,bm⟩
        ⟨z,hz,(ag_rows w lm am_refl am_refl).mp lz⟩
    have merge : ∀ i, carrier b i ∨ BYqImage Q e o q m i → carrier d i := by
      rintro i (⟨l,hl,lb,ok,li⟩|mi)
      · exact ⟨l,hl,within_trans w lb ⟨s,hs,bs⟩,ok,li⟩
      exact ⟨m,hm,md,avoid,mi⟩
    have part := byq_add w left right apart merge
    obtain ⟨z,scan⟩ := bo_exists w part.1 (rc_null am_refl) hn
    exact ⟨_,z,part,scan,byw_combine w hE hx hy ji (bwy_scan w left.1 right.1 src dst scan)
      add paid pay⟩
  obtain ⟨H,a,part,scan,paid⟩ := build
  obtain ⟨b,aa⟩ := (an_group w).reversible.toProbeSum.total a a
  have vb := byw_half w hE nE hr (byq_count w part scan) two four Er br rr cz cheap paid aa
  have lift : ∀ c d, Within Q e o a c → IntrinsicSum Q c c d → Within Q e o v d :=
    fun _ _ ac cc => within_trans w vb (bds_harmonic_add w ac ac aa cc)
  refine ⟨fun _ _ dst cc => lift _ _ (byq_le w part data (fun _ _ _ _ _ hit => hit)
    scan dst) cc,?_⟩
  intro c d dst cc
  refine lift c d (byq_le w part (bsp_rough_data w data ht nt) ?_ scan dst) cc
  rintro i b _ _ ⟨m,hm,_,ok,mi⟩ ⟨hb,z,iz,sign⟩
  refine ⟨hb,z,.inr ⟨?_,iz⟩,sign⟩
  intro p hp pi' pt
  exact byq_image_fresh w hq.1 hm mi hp
    (fun pq => qt (cd_move w pt (bhc_prime w hp hq pq) am_refl))
    (fun pm => ok p hp pm (cd_trans w pt ts)) pi'

#print axioms byw_pack
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
