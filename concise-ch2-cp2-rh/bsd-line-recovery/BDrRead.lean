import BDrLines
import BGdCoeff
import BGdSpans
import BIvSame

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

variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- Agreement at the second total suffices in the presence of the
    four line relations. Retain the actual outputs at every endpoint. -/
def BDrRead (Q : X → X → Prop) (e o A B h E J g : X) : Prop :=
  SameRow Q A E ∧ SameRow Q B J ∧ SameRow Q h g ∧
  (∀ n x, BUCoeff Q e o A B h n x ↔ BUCoeff Q e o E J g n x) ∧
  ∀ i j G I, BORepeat Q e o (BUCoeff Q e o A B h) i G →
    BORepeat Q e o (BUCoeff Q e o E J g) j I →
    (∀ n, IntrinsicSum Q e e n → ((∃ t, BOTotal Q e o G n t ∧ BOTotal Q e o I n t) ↔
      SameRow Q i j)) ∧
    (SameRow Q i j →
      (∀ C, BUChain Q e o A B i C → ∃ H, BUChain Q e o E J j H ∧ ∀ z, C z ↔ H z) ∧
      (BUIndependent Q e o A B i ↔ BUIndependent Q e o E J j) ∧
      BOAgree Q e o G I ∧ (∀ n x, BOTotal Q e o G n x ↔ BOTotal Q e o I n x) ∧
      (BOFades Q e o (BUCoeff Q e o A B h) i ↔ BOFades Q e o (BUCoeff Q e o E J g) j))

theorem bdr_second (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (src : BOData Q e o F) (out : BOData Q e o H)
    (fe : F e e) (fo : F n o) (he : H e e) (ho : H n o)
    (left : BORepeat Q e o F i G) (right : BORepeat Q e o H j I) :
    (∃ t, BOTotal Q e o G n t ∧ BOTotal Q e o I n t) ↔ SameRow Q i j := by
  have grp := an_group w
  obtain ⟨a,ni⟩ := grp.reversible.toProbeSum.total n i
  have first := bo_second w two fe fo left ni
  constructor
  · rintro ⟨t,gt,it⟩
    have hn := rc_succ (count_one w) two
    have nn := roc_live w (count_one w) two
    obtain ⟨b,nj⟩ := grp.reversible.toProbeSum.total n j
    have last := bo_second w two he ho right nj
    have at' := (bo_sum_data w (bo_sum_data w (bo_layer w src left).2)).2.2 n n a t hn nn am_refl first gt
    have tb := (bo_sum_data w (bo_sum_data w (bo_layer w out right).2)).2.2 n n t b hn nn am_refl it last
    exact grp.cancel ni nj (am_trans at' tb)
  intro ij
  exact ⟨a,first,bo_second w two he ho right ((ag_rows w am_refl ij am_refl).mp ni)⟩

/-- Copy the two original scans without any auxiliary list or clearing. -/
theorem bdr_total (w : rw_marked Q e o f M D P)
    (out : BOData Q e o G) (eq : BOAgree Q e o F G)
    (read : BOTotal Q e o F n x) : BOTotal Q e o G n x := by
  have step : ∀ i u, rc_count Q e o i → ¬ SameRow Q i o → F i u →
      ∃ v, G i v ∧ SameRow Q u v := by
    intro i u hi ni iu
    obtain ⟨v,iv⟩ := out.1 i hi ni
    exact ⟨v,iv,eq i u v hi ni iu iv⟩
  exact biv_copy w (fun _ u _ _ hit => ⟨u,biv_copy w step hit,am_refl⟩) read

theorem bdr_read (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h)
    (first : BDrLines Q e o A B x u v a b c d) (last : BDrLines Q e o E J x u v a b c d) :
    Whole Q e o E ∧ Whole Q e o J ∧ (∃ g, BUMask Q e o E J g) ∧
    ∀ g, BUMask Q e o E J g → BDrRead Q e o A B h E J g := by
  obtain ⟨ae,bj⟩ := bdr_rigid w first last
  have hE := bo_whole w hA ae
  have hJ := bo_whole w hB bj
  refine ⟨hE,hJ,(bu_mask w hE hJ).1,?_⟩
  intro g other
  obtain ⟨hg,coeff⟩ := bgd_coeff w hA hB ae bj mask other
  have src := (bu_reading w hA hB mask).1
  have out := (bu_reading w hE hJ other).1
  have same : BOAgree Q e o (BUCoeff Q e o A B h) (BUCoeff Q e o E J g) :=
    fun n a b hn nn left right => out.2.2 n n a b hn nn am_refl ((coeff n a).mp left) right
  refine ⟨ae,bj,hg,coeff,?_⟩
  intro i j G I left right
  constructor
  · intro n two
    obtain ⟨_,ee,_,t,ht,rt⟩ := ((bu_mask w hA hB).2 h mask).2.1
    have zero := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
    have prime : CountPrime Q e o n :=
      ⟨rc_succ (count_one w) two,ri_two_live w two,
        fun ne => am_one_live w (rc_injective w two zero ne),
        fun _ _ hx hy => factor_two w hx hy two⟩
    have nh : CountDvd Q e o n h :=
      ⟨t,ht,am_move w rt ((an_group w).single ee two) am_refl am_refl⟩
    have no : BUCoeff Q e o A B h n o := bu_at w prime (.inl ⟨nh,am_refl⟩) (am_null w)
    exact bdr_second w two src out (bu_start am_refl am_refl) no
      (bu_start am_refl am_refl) ((coeff n o).mp no) left right
  intro ij
  have rows := (bo_layers w src out left right ij).mpr same
  have data := (bo_layer w src left).2
  have dst := (bo_layer w out right).2
  have rev : BOAgree Q e o I G :=
    fun _ _ _ hi ni l r => am_rev (rows _ _ _ hi ni r l)
  refine ⟨fun _ => bgd_spans w ae bj ij,?_,rows,
    fun _ _ => ⟨bdr_total w dst rows,bdr_total w data rev⟩,?_⟩
  · constructor
    · rintro ⟨C,chain⟩
      obtain ⟨H,path,_⟩ := bgd_spans w ae bj ij chain
      exact ⟨H,path⟩
    rintro ⟨H,path⟩
    obtain ⟨C,chain,_⟩ := bgd_spans w (am_rev ae) (am_rev bj) (am_rev ij) path
    exact ⟨C,chain⟩
  exact (bo_replace w src out same right ij).trans
    (bo_replace w out out (fun n _ _ hn nn => out.2.2 n n _ _ hn nn am_refl) right am_refl).symm

#print axioms BDrRead
#print axioms bdr_second
#print axioms bdr_total
#print axioms bdr_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
