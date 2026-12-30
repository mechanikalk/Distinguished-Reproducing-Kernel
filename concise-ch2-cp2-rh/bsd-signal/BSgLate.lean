import BRvReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f r d t n a x y z : X} {F G : X → X → Prop}

/-- A property of the blank row closed under addition passes from
    entries through the cutoff to both running sums there. -/
theorem bsg_late_total (w : rw_marked Q e o f M D P) (A : X → Prop)
    (zero : ∀ u, SameRow Q u o → A u)
    (add : ∀ u v s, A u → A v → IntrinsicSum Q u v s → A s)
    (early : ∀ i u, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o i r → F i u → A u)
    (nr : Within Q e o n r) (read : BOTotal Q e o F n x) : A x := by
  have pass {H : X → X → Prop}
      (step : ∀ i u, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o i r → H i u → A u)
      {m v : X} (mr : Within Q e o m r) (scan : BOScan Q e o H o m v) : A v := by
    refine scan (fun i u => Within Q e o i r → A u) (fun _ u _ uo _ => zero u uo) ?_ mr
    intro i j u s hi ih ij hit jr
    have hj := rc_succ hi ij
    obtain ⟨_,b,jb,ub⟩ := hit.resolve_right (fun no => no.1 (cd_zero w hj am_refl))
    exact add u b s (ih (within_trans w ⟨e,count_one w,ij⟩ jr))
      (step j b hj (roc_live w hi ij) jr jb) ub
  exact pass (H := BOScan Q e o F o) (fun _ _ _ _ ir => pass early ir) nr read

/-- Before the cutoff only the unit can survive the base slice.
    Every nonunit has a prime divisor already covered by t. -/
theorem bsg_late_unit (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (one : G e e) (cover : BACovers Q e o r t)
    (nr : Within Q e o n r) (read : BOTotal Q e o (BSlSlice Q e o e t G) n y) :
    rc_count Q e o y := by
  refine bsg_late_total w (rc_count Q e o) (fun _ yo => rc_null yo)
    (fun _ _ _ => count_add w) ?_ nr read
  rintro i u _ ni ir (⟨m,hm,emi,hit⟩|⟨_,uo⟩)
  · rcases hit with ⟨_,uo⟩|⟨clear,b,emb,bu⟩
    · exact rc_null uo
    rcases hs_row_cases w m e with me|ne
    · have eb := am_congr w am_one_left emb am_refl (am_rev me)
      exact count_move w (count_one w) (data.2.2 e b e u (count_one w) (am_one_live w) eb one bu)
    have nm := fun mo => ni ((am_zero w emi).mpr (.inr mo))
    obtain ⟨p,hp,pm⟩ := count_prime_factor w hm nm ne
    have mi := am_congr w am_one_left emi am_refl am_refl
    have pi' := cd_move w pm am_refl mi
    exact (clear p hp pm (cover p hp.1 hp.2.1
      (within_trans w (divisor_within w hp.1 ni pi') ir))).elim
  exact rc_null uo

/-- A strict excess over the base slice must occur beyond the cutoff.
    The slice at d cannot contribute any term through r, even after
    multiplying its total by an arbitrary scalar. -/
theorem bsg_late (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (one : G e e)
    (hr : rc_count Q e o r) (cover : BACovers Q e o r t)
    (hd : rc_count Q e o d) (rd : Smaller Q e o r d)
    (hn : rc_count Q e o n)
    (u : BOTotal Q e o (BSlSlice Q e o d t G) n x)
    (v : BOTotal Q e o (BSlSlice Q e o e t G) n y)
    (ax : am_mul Q e o a x z) (lt : Smaller Q e o y z) : Smaller Q e o r n := by
  refine (bds_bound w (.inl hn) hr).resolve_right ?_
  intro nr
  have xo : SameRow Q x o := by
    refine bsg_late_total w (fun b => SameRow Q b o) (fun _ bo => bo)
      (fun _ _ _ io jo ij => am_trans (am_rev ((rc_add_zero w jo).mp ij)) io) ?_ nr u
    rintro i b _ ni ir (⟨m,hm,dm,_⟩|⟨_,bo⟩)
    · exact (read_no_back w rd (within_trans w (divisor_within w hd ni ⟨m,hm,dm⟩) ir)).elim
    exact bo
  have zo := (am_zero w ax).mpr (.inr xo)
  exact read_no_back w lt ⟨y,bsg_late_unit w data one cover nr v,
    an_swap w ((rc_add_zero w zo).mpr am_refl)⟩

#print axioms bsg_late_total
#print axioms bsg_late_unit
#print axioms bsg_late
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
