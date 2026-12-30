import BPfFlat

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
variable {E₀ : X → Prop}

/-- A finite selection is still available at every later endpoint.
    Empty steps add no charge, including at a change of representative. -/
theorem bpf_extend (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hn : rc_count Q e o n) (an' : Within Q e o a n)
    (scan : BOScan Q e o (BPfFew Q e o C r) o a y) :
    BOScan Q e o (BPfFew Q e o C r) o n y := by
  have move : ∀ b, SameRow Q a b → BOScan Q e o (BPfFew Q e o C r) o b y := by
    intro b ab
    rcases bo_cases scan with ⟨ao,yo⟩|⟨i,u,hi,prev,ia,inc⟩
    · exact bo_start (am_trans (am_rev ab) ao) yo
    have ib := (ag_rows w am_refl am_refl ab).mp ia
    obtain ⟨_,v,hit,uv⟩ := inc.resolve_right (fun no => no.1 (cd_zero w ha am_refl))
    refine bo_next hi prev ib (.inl ⟨cd_zero w (rc_succ hi ib) am_refl,v,?_,uv⟩)
    rcases hit with vo|⟨ve,cap⟩
    · exact .inl vo
    refine .inr ⟨ve,?_⟩
    intro t x ht nt all read
    have data := bo_repeat_data w (bpg_unit w ht)
    have na := roc_live w hi ia
    obtain ⟨z,az⟩ := data.1 a ha na
    obtain ⟨k,hk,zk⟩ := cap t z ht nt
      (fun p eligible pa => all p eligible (cd_move w pa am_refl ab)) az
    exact ⟨k,hk,(ag_rows w (data.2.2 a b z x ha na ab az read) am_refl am_refl).mp zk⟩
  refine rc_induct hn (fun b => Within Q e o a b →
    BOScan Q e o (BPfFew Q e o C r) o b y) ?_ ?_ an'
  · rintro b bo ⟨i,hi,ai⟩
    exact move b (am_trans (ro_proper w (roc_nonnegative w ha) (roc_nonnegative w hi)
      ((ag_rows w am_refl am_refl bo).mp ai)).1 (am_rev bo))
  intro b c hb ih bc ac
  rcases hs_row_cases w a c with eq|ne
  · exact move c eq
  exact bo_next hb (ih (bqh_back w bc ac ne)) bc (.inl
    ⟨cd_zero w (rc_succ hb bc) am_refl,o,.inl am_refl,(rc_add_zero w am_refl).mpr am_refl⟩)

/-- The same square test as for signed totals, now applied to the
    exceptional indices. No fixed selection or decidability is required. -/
theorem bpf_thin (w : rw_marked Q e o f M D P)
    (flat : BSzFlat Q e o (BPfFew Q e o C r)) : BOThin Q e o (BPfFew Q e o C r) := by
  intro k hk _
  obtain ⟨c,hc,late⟩ := flat k hk
  refine ⟨c,hc,?_⟩
  intro n u v m hn _ cn total ku nn
  refine total (fun a x => Within Q e o a n → ∀ y z, am_mul Q e o k x y →
    am_mul Q e o a n z → Box Q e o y z) ?_ ?_ (bo_inside w) v m ku nn
  · intro a x ao xo _ y z kx an'
    exact ⟨o,rc_null am_refl,⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr
      (am_rev ((am_zero w an').mpr (.inl ao)))⟩,.inl ((am_zero w kx).mpr (.inr xo))⟩
  intro a b x y ha ih ab step bn z l ky bl
  have hb := rc_succ ha ab
  obtain ⟨_,d,read,xd⟩ := step.resolve_right (fun no => no.1 (cd_zero w hb am_refl))
  obtain ⟨f',kx,_⟩ := am_total w (cd_axis w hk) x
  obtain ⟨g,hg,kd⟩ := cd_mul w hk (bsz_div_scan w (fun _ _ _ _ h => (bpf_pos w h).1) read)
  obtain ⟨i,_,an'⟩ := cd_mul w ha hn
  have gn := late n d g hn cn (bpf_extend w hb hn bn read) kd
  exact be_plus w (ih (within_trans w ⟨e,count_one w,ab⟩ bn) f' i kx an')
    (be_extent w gn (be_self w hg)) (ag_distrib w xd kx kd ky)
    (ad_right w (an_group w) ab an' am_one_left bl)

#print axioms bpf_extend
#print axioms bpf_thin
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
