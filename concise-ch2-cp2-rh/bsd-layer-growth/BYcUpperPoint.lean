import BYcUpperColumn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P F G H I : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z A B h g g' N : X}

/-- Divisor scans at an index avoiding p only read divisors avoiding p.
    The two layers thus have identical magnitudes at every such index. -/
theorem byc_upper_same (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (hg : rc_count Q e o g) (hp : CountPrime Q e o p) (prod : am_mul Q e o p g g')
    (path : BORepeat Q e o (BUCoeff Q e o A B g) i G)
    (next : BORepeat Q e o (BUCoeff Q e o A B g') i H) :
    ∀ n x y, rc_count Q e o n → ¬ SameRow Q n o → ¬ CountDvd Q e o p n →
      BSmSize Q e o G n x → BSmSize Q e o H n y → SameRow Q x y := by
  have paired : ∃ I, BORepeat Q e o (BUCoeff Q e o A B g') i I ∧
      ∀ n y, ¬ CountDvd Q e o p n → G n y → I n y := by
    refine path (fun j U => ∃ I, BORepeat Q e o (BUCoeff Q e o A B g') j I ∧
      ∀ n y, ¬ CountDvd Q e o p n → U n y → I n y) ?_ ?_
    · intro _ io
      exact ⟨_,bo_begin io,fun _ _ => be_keep w hA hB hg hp prod⟩
    rintro _ _ U ⟨I,prior,keep⟩ step
    refine ⟨_,bo_more prior step,?_⟩
    intro n y pn scan
    refine scan (fun j v => BOScan Q e o I n j v) (fun _ _ io yo => bo_start io yo) ?_
    intro j k x y hj old jk entry
    refine bo_next hj old jk ?_
    rcases entry with ⟨hit,a,ka,xa⟩|miss
    · exact .inl ⟨hit,a,keep k a (fun pk => pn (cd_trans w pk hit)) ka,xa⟩
    exact .inr miss
  obtain ⟨I,prior,keep⟩ := paired
  have base := bu_data w (bu_law w hA hB (count_mul w hp.1 hg prod))
  have same := (bo_layers w base base prior next am_refl).mpr
    (fun j u v hj nj => base.2.2 j j u v hj nj am_refl)
  rintro n x y hn nn pn ⟨hx,a,na,ax⟩ ny
  exact bcl_magnitudes w (bo_layer w base prior).2 same n x y hn nn
    ⟨hx,a,keep n a pn na,ax⟩ ny

/-- Remove one p in the full power block at n. The cofactor is
    unchanged, so the bound at adjacent powers also bounds the two
    magnitudes at the original indices. -/
theorem byc_upper_multiple (w : rw_marked Q e o f M D P)
    (out : BOData Q e o H) (fac : BBFactors Q e o H) (hp : CountPrime Q e o p)
    (column : ∀ k a b x y, rpow_at Q e o p k a → am_mul Q e o p a b → H a x → H b y →
      rc_count Q e o x ∧ rc_count Q e o y ∧ ∃ u, am_mul Q e o i x u ∧ Within Q e o y u)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (pn : CountDvd Q e o p n) :
    ∃ j, rc_count Q e o j ∧ ¬ SameRow Q j o ∧ am_mul Q e o p j n ∧
      ∀ x y t, BSmSize Q e o H j x → BSmSize Q e o H n y → am_mul Q e o i x t →
        Within Q e o y t := by
  obtain ⟨k,b,a,_,nk,pow,ha,miss,ba⟩ := bx_block_exists w hn nn hp pn
  obtain ⟨l,c,old,_,pc⟩ := (rpow_cases pow).resolve_left (fun h => nk h.1)
  have hc := bmo_count w hp.1 old
  have nc := bmo_live w hp.2.1 old
  have na := fun ao => miss (cd_zero w hp.1 ao)
  obtain ⟨j,hj,ca⟩ := cd_mul w hc ha
  have nj := aq_live w ca nc na
  refine ⟨j,hj,nj,bhc_assoc w pc ca ba,?_⟩
  intro x y t jx ny ix
  obtain ⟨r,cr⟩ := out.1 c hc nc
  obtain ⟨s,bs⟩ := out.1 b (bmo_count w hp.1 pow) (bmo_live w hp.2.1 pow)
  obtain ⟨hr,hs,u,ir,su⟩ := column l c b r s old pc cr bs
  have size := bmag_size_data w out
  obtain ⟨v,av⟩ := size.1 a ha na
  obtain ⟨m,_,rv⟩ := cd_mul w hr av.1
  obtain ⟨d,_,sv⟩ := cd_mul w hs av.1
  have jm := bmd_slice_size w out fac hp old ha na miss ca ⟨hr,r,cr,.inl am_refl⟩ av rv
  have nd := bmd_slice_size w out fac hp pow ha na miss ba ⟨hs,s,bs,.inl am_refl⟩ av sv
  have rx := am_move w rv am_refl am_refl (size.2.2 j j m x hj nj am_refl jm jx)
  have sy := am_move w sv am_refl am_refl (size.2.2 n n d y hn nn am_refl nd ny)
  exact be_mono w av.1 su (aq_comm w sy (cd_axis w av.1))
    (aq_comm w (am_compose w ir rx ix) (cd_axis w av.1))

#print axioms byc_upper_same
#print axioms byc_upper_multiple
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
