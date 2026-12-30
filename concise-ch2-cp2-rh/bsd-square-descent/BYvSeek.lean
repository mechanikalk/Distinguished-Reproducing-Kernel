import BYvCompare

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

/-- Force one sign within a prescribed interval. No infinite choice of
    endpoints is used. The hypothesis on the gap reads 2 H_N < k (H_N-H_c). -/
theorem byv_seek (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hm : rc_count Q e o m) (sign : SameRow Q m j ∨ IntrinsicSum Q m j o)
    (hc : rc_count Q e o c) (cN : Within Q e o c N) (hN : rc_count Q e o N)
    (nN : ¬ SameRow Q N o)
    (two : IntrinsicSum Q e e p) (four : IntrinsicSum Q p p q) (six : IntrinsicSum Q q p a)
    (hk : rc_count Q e o k) (am : am_mul Q e o a m d) (kd : am_mul Q e o k d b)
    (hl : rc_count Q e o l) (nl : ¬ SameRow Q l o) (hh : rc_count Q e o h)
    (rows : BOData Q e o F)
    (rule : ∀ i y, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o i N →
      F i y → rc_count Q e o y ∧ am_mul Q e o i y l)
    (old : BOScan Q e o F o c u) (scan : BOScan Q e o F o N h)
    (ut : IntrinsicSum Q u t h) (kt : am_mul Q e o k t r)
    (double : IntrinsicSum Q h h s) (gap : Smaller Q e o s r)
    (mass : BOScan Q e o (BCnPart Q e o G l) o N v)
    (budget : ∀ r, am_mul Q e o l b r → ∀ i, rc_count Q e o i → ¬ SameRow Q i o →
      Within Q e o i N → BHsArea Q e o G r h i) :
    BYvAbove Q e o G j c N := by
  have hp := rc_succ (count_one w) two
  have ha := count_add w (count_add w hp hp four) hp six
  have hj : Whole Q e o j := sign.elim (fun mj => .inl (count_move w hm mj))
    (fun mj => .inr ⟨m,hm,mj⟩)
  have aj := am_star_axis w (whole_real w hj)
  obtain ⟨x,jv,_⟩ := am_total w aj v
  obtain ⟨y,ax,_⟩ := am_total w (cd_axis w ha) x
  obtain ⟨z,hy⟩ := (an_group w).reversible.toProbeSum.total h y
  rcases byv_search w data hj hc two four six rows rule mass scan jv ax hy with
    hit|⟨i,g,D₁,X₁,A,B,hi,ic,ig,read,jD,aX,gA,zB⟩
  · exact hit
  obtain ⟨j₁,hj₁,ij⟩ := ic
  obtain ⟨_,_,_,h₁,gu,_⟩ := bds_harmonic_block w rows hi hN hl rule ig hj₁ ij cN old
  have hb := count_mul w hk (count_mul w ha hm am) kd
  obtain ⟨_,_,lb⟩ := cd_mul w hl hb
  have areas := budget _ lb
  obtain ⟨_,ky,_⟩ := am_total w (cd_axis w hk) y
  obtain ⟨_,kA,_⟩ := am_total w (cd_axis w hk) A
  have ex := byv_control w data hm sign ha hk am kd hl nl hh lb
    (fun _ => areas N hN nN (bo_inside w)) mass jv ax ky
  have ev := byv_control w data hm sign ha hk am kd hl nl hh lb
    (fun ni => areas i hi ni (within_trans w ⟨j₁,hj₁,ij⟩ cN)) read jD aX kA
  exact (read_no_back w gap
    (byv_compare w hk ut ⟨_,h₁,gu⟩ hy gA zB kt double ky kA ex ev)).elim

#print axioms byv_seek
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
