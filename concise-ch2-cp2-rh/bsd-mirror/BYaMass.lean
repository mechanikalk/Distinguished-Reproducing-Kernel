import BYaHit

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

/-- Apply the half-unit estimate beyond the given endpoint,
    retaining just the original exclusion in the conclusion. -/
theorem bya_block (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (two : IntrinsicSum Q e e p) (axis : SameRow Q A o ∨ SameRow Q B o)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hb : rc_count Q e o b) (nb : ¬ SameRow Q b o) :
    ∃ n, BAInterval Q e o (BNpOnly Q e o (BSpRough Q e o t (BUCoeff Q e o A B h))) p b n := by
  have data := (bu_reading w hA hB mask).1
  have ha := rc_succ (count_one w) two
  have src := bnp_only w (bsp_rough_data w data ht nt)
  obtain ⟨d,hd,nd,early⟩ := count_common_multiple w hb
  obtain ⟨u,hu,td⟩ := cd_mul w ht hd
  have nu := aq_live w td nt nd
  have out := bnp_only w (bsp_rough_data w data hu nu)
  obtain ⟨n,l,v,y,hn,hl,nl,cover,charge,av,ly⟩ := bya_hit w hA hB mask nh axis hu nu two
  refine ⟨n,bnp_interval w src out ?_ ?_ hb nb hn hl nl cover charge ha av ly⟩
  · rintro m x y hm nm orig (⟨power,⟨_,yo⟩|⟨avoid,my⟩⟩|⟨_,yo⟩)
    · exact .inl yo
    · have keep : BSpAvoid Q e o t m :=
        fun p hp pm pt => avoid p hp pm (cd_trans w pt ⟨d,hd,td⟩)
      exact .inr (src.2.2 m m y x hm nm am_refl (.inl ⟨power,.inr ⟨keep,my⟩⟩) orig)
    exact .inl yo
  rintro m y hm nm mb (⟨⟨p,k,hp,pow,nk⟩,⟨_,yo⟩|⟨avoid,_⟩⟩|⟨_,yo⟩)
  · exact yo
  · have pm := (multiplicity_support w hp ((multiplicity_power w hp pow p).1 am_refl)).mpr nk
    have pd := cd_trans w pm (early m hm nm mb)
    exact (avoid p hp pm (cd_trans w pd ⟨t,ht,aq_comm w td (cd_axis w hd)⟩)).elim
  exact yo

/-- The same coefficient at every layer, after every exclusion.
    No growth bound or choice of a rank enters the proof. -/
theorem bya_mass (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (axis : SameRow Q A o ∨ SameRow Q B o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) :
    BAUnbounded Q e o (BNpOnly Q e o (BSpRough Q e o t G)) := by
  have src := (bu_reading w hA hB mask).1
  obtain ⟨p,two⟩ := (an_group w).reversible.toProbeSum.total e e
  refine bwy_transfer_mass w hA hB mask nh (bo_begin am_refl) ?_ path ht nt
  intro s hs ns
  exact bsp_tail_unbounded w (bnp_only w (bsp_rough_data w src hs ns))
    (rc_succ (count_one w) two) (ri_two_live w two)
    (fun _ => bya_block w hA hB mask nh two axis hs ns)

/-- In these two families the full marked prime test now has
    exactly the same answers as the original independence test. -/
theorem bya_run (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (axis : SameRow Q A o ∨ SameRow Q B o) :
    BWsRun Q e o A B h i ↔ BUIndependent Q e o A B i := by
  refine (bwy_run w hA hB mask nh (i := o) (bo_begin am_refl)).trans
    ⟨fun pair => pair.1,fun chain => ⟨chain,?_⟩⟩
  exact fun _ => bya_mass w hA hB mask nh axis (bo_begin am_refl)

#print axioms bya_block
#print axioms bya_mass
#print axioms bya_run
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
