import OPGapEscape

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- No shifted square lies between the two endpoints, inclusive. -/
def OPGapBand (Q : X → X → Prop) (e o h x y : X) : Prop :=
  ∀ a b c, rc_count Q e o a → am_mul Q e o a a b → IntrinsicSum Q b h c →
    Within Q e o x c → Within Q e o c y → False

/-- Scan possible roots through the right endpoint. This supplies
    a witness or an empty band by comparisons of counts. -/
theorem op_gap_band (w : rw_marked Q e o f M D P)
    (hh : rc_count Q e o h) (hx : rc_count Q e o x) (hy : rc_count Q e o y) :
    (∃ a b c, rc_count Q e o a ∧ am_mul Q e o a a b ∧ IntrinsicSum Q b h c ∧
      Within Q e o x c ∧ Within Q e o c y) ∨ OPGapBand Q e o h x y := by
  let Found := ∃ a b c, rc_count Q e o a ∧ am_mul Q e o a a b ∧ IntrinsicSum Q b h c ∧
    Within Q e o x c ∧ Within Q e o c y
  let Miss (a : X) := ∀ b c, am_mul Q e o a a b → IntrinsicSum Q b h c →
    Within Q e o x c → Within Q e o c y → False
  have move : ∀ a b, SameRow Q a b → Miss a → Miss b :=
    fun _ _ ab no _ _ bb => no _ _ (am_move w bb (am_rev ab) (am_rev ab) am_refl)
  have test (a : X) (ha : rc_count Q e o a) : Found ∨ Miss a := by
    obtain ⟨b,hb,aa⟩ := cd_mul w ha ha
    obtain ⟨c,bh⟩ := (an_group w).reversible.toProbeSum.total b h
    have hc := count_add w hb hh bh
    have miss (no : Within Q e o x c → Within Q e o c y → False) : Miss a := by
      rintro r s ar rh ⟨i,hi,xi⟩ ⟨j,hj,sj⟩
      have sc := (an_group w).single
        ((ag_rows w (am_congr w ar aa am_refl am_refl) am_refl am_refl).mp rh) bh
      exact no ⟨i,hi,(ag_rows w am_refl am_refl sc).mp xi⟩
        ⟨j,hj,(ag_rows w sc am_refl am_refl).mp sj⟩
    rcases op_bound w hx hc with xc|cx
    · rcases op_bound w hc hy with cy|yc
      · exact .inl ⟨a,b,c,ha,aa,bh,xc,cy⟩
      exact .inr (miss (fun _ cy => read_no_back w yc cy))
    exact .inr (miss (fun xc _ => read_no_back w cx xc))
  rcases cd_scan w hy Found Miss move test with hit|none
  · exact .inl hit
  right
  intro a b c ha aa bh xc cy
  exact none a ha (within_trans w (count_square_bound w ha aa)
    (within_trans w ⟨h,hh,bh⟩ cy)) b c aa bh xc cy

#print axioms OPGapBand
#print axioms op_gap_band
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
