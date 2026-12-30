import BYuCost
import BYuLocate
import BYuLower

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

/-- A negative prime power on the original row, with explicit cutoff. -/
def BYuPower (Q : X → X → Prop) (e o A B h t N p : X) : Prop :=
  CountPrime Q e o p ∧ ¬ CountDvd Q e o p h ∧ ¬ CountDvd Q e o p t ∧
    ∃ k d z, rpow_at Q e o p k d ∧ ¬ SameRow Q k o ∧ Within Q e o d N ∧
      BUCoeff Q e o A B h d z ∧ Smaller Q e o z o

/-- A single square comparison after removal forces a power on the
    original row. The test is at any depth. The conclusion is at zero. -/
theorem byu_force (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (hh : rc_count Q e o h) (ht : rc_count Q e o t) (th : am_mul Q e o t h g)
    (ng : ¬ SameRow Q g o) (path : BORepeat Q e o (BUCoeff Q e o A B g) i G)
    (two : IntrinsicSum Q e e p) (gs : IntrinsicSum Q g e s)
    (sp : am_mul Q e o s p a) (pa : am_mul Q e o p a b) (pb : am_mul Q e o p b c)
    (hy : rc_count Q e o y) (ny : ¬ SameRow Q y o)
    (hk : rc_count Q e o k) (ck : am_mul Q e o c k u)
    (ue : IntrinsicSum Q u e l) (ll : am_mul Q e o l l q) (qy : Within Q e o q y)
    (by' : am_mul Q e o b y m) (mm : am_mul Q e o m m N)
    (total : BOTotal Q e o G m z) (bound : BEBox Q e o e k m z) :
    ∃ p, BYuPower Q e o A B h t N p := by
  have hg := count_mul w ht hh th
  have hs := rc_succ hg gs
  have hp := rc_succ (count_one w) two
  have np := ri_two_live w two
  have hc := count_mul w hp (count_mul w hp (count_mul w hs hp sp) pa) pb
  have hl := rc_succ (count_mul w hc hk ck) ue
  obtain ⟨r,yy⟩ := (an_group w).reversible.toProbeSum.total y y
  obtain ⟨n,hn,sr⟩ := cd_mul w hs (count_add w hy hy yy)
  have pr := (ri_double w two).mpr yy
  have nn := aq_live w sr (roc_live w hg gs) (aq_live w pr np ny)
  have pm := bhc_assoc w pa (am_compose w sp pr sr) by'
  have step := (ri_double w two).mp pm
  have hm := count_add w hn hn step
  have nm := aq_live w pm np nn
  have hN := count_mul w hm hm mm
  have nN := aq_live w mm nm nm
  have data := bu_data w (bu_law w hA hB hg)
  obtain ⟨_,_,f',loss⟩ := bcl_exact w data hN nN
  have detect := bng_cut w data (bu_start am_refl am_refl) hN nN loss
  rcases hs_row_cases w f' o with fo|nf
  · have pos : ∀ j z, rc_count Q e o j → ¬ SameRow Q j o → Within Q e o j N →
        BUCoeff Q e o A B g j z → rc_count Q e o z := by
      intro j v hj nj jN jv
      exact (bul_sign w (data.2.1 j v hj nj jv)).resolve_right
        (fun neg => detect.mpr ⟨j,v,hj,nj,jN,jv,neg⟩ fo)
    obtain ⟨v,hv,ly⟩ := cd_mul w hl hy
    obtain ⟨r',_,nv⟩ := cd_mul w hn hv
    obtain ⟨β,_,kt⟩ := cd_mul w hk hN
    have low := byu_lower w hA hB hg ng path gs hl hy ll qy yy sr step mm ly nv pos total
    obtain ⟨j,hj,nj,_,add⟩ := byu_cost w two hy ny hk sp pa pb ck ue yy sr hn nn step mm ly nv kt
    exact (read_no_back w (show Smaller Q e o β r' from ⟨j,hj,nj,add⟩)
      (within_trans w low (bk_upper w (be_read w bound am_one_left mm kt)))).elim
  obtain ⟨j,v,hj,nj,jN,jv,neg⟩ := detect.mp nf
  obtain ⟨p',l',d,z',prime,ph,pt,pow,nl,dj,dz,below⟩ := byu_locate w hA hB hh ht th hj nj jv neg
  exact ⟨p',prime,ph,pt,l',d,z',pow,nl,within_trans w
    (divisor_within w (bmo_count w prime.1 pow) nj dj) jN,dz,below⟩

#print axioms BYuPower
#print axioms byu_force
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
