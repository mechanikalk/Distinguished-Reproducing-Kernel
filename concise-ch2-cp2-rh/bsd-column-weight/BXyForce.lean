import BXyStop
import BXyUpper
import BMcStage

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

/-- At a single endpoint 2s⁴ compare the large reciprocal
    magnitude with the signed reciprocal mean of the same row.
    Failure of the finite budget is an explicit alternative. -/
theorem bxy_force (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (one : F e e) (fac : BBFactors Q e o F)
    (hg : rc_count Q e o g) (ng : ¬ SameRow Q g o)
    (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (two : IntrinsicSum Q e e p) (four : IntrinsicSum Q p p q)
    (qt : am_mul Q e o q t b) (qb : am_mul Q e o q b z)
    (hd : rc_count Q e o d) (dz : am_mul Q e o d z c) (cc : IntrinsicSum Q c c j)
    (qj : am_mul Q e o q j k) (ka : IntrinsicSum Q k e a)
    (scale : BMcCover Q e o s t a (BSmSize Q e o (BSpRough Q e o g F)))
    (high : ∀ n l u A y Z, rc_count Q e o n → ¬ SameRow Q n o →
      BXqBudget Q e o (BSpRough Q e o g F) n E →
      rc_count Q e o l → BACovers Q e o n l → BCnCovers Q e o n l →
      BOScan Q e o (BNpPart Q e o (BAOnes Q e) l) o n u →
      BOTotal Q e o (BSpSlice Q e o (BSpRough Q e o g F) l) n A →
      am_mul Q e o d u y → am_mul Q e o n y Z → Within Q e o A Z) :
    BWsHit Q e o (BSpRough Q e o g F) p ∨
      ∃ n, rc_count Q e o n ∧ ¬ BXqBudget Q e o (BSpRough Q e o g F) n E := by
  have src := bsp_rough_data w data hg ng
  have hp := rc_succ (count_one w) two
  have hq := count_add w hp hp four
  have hz := count_mul w hq (count_mul w hq ht qt) qb
  have hc := count_mul w hd hz dz
  have ha := rc_succ (count_mul w hq (count_add w hc hc cc) qj) ka
  obtain ⟨i,hi,ss⟩ := cd_mul w hs hs
  obtain ⟨m,hm,ii⟩ := cd_mul w hi hi
  obtain ⟨_,nm,sm⟩ := bmag_bounds w hs ns hs ns ss ii
  obtain ⟨n,mn⟩ := (an_group w).reversible.toProbeSum.total m m
  have hn := count_add w hm hm mn
  have nn := aq_live w ((ri_double w two).mpr mn) (ri_two_live w two) nm
  have lim : Within Q e o m n := ⟨m,hm,mn⟩
  obtain ⟨l,r,hl,nl,cover,tl,hr,nr,all,triples⟩ := bws_clear w ht nt hn
  have mc : BACovers Q e o m l := fun _ hy ny ym => cover _ hy ny (within_trans w ym lim)
  have sc : BACovers Q e o s l := fun _ hy ny ys => mc _ hy ny (within_trans w ys sm)
  obtain ⟨u,left⟩ := bo_exists w (bnp_part w (ba_ones w) hl) (rc_null am_refl) hs
  obtain ⟨hu,nu⟩ := bws_live w hs ns hl nl left
  obtain ⟨v,right⟩ := bo_exists w (bnp_part w (ba_ones w) hr) (rc_null am_refl) hn
  have hv := (biv_seen w right (fun _ _ _ _ _ => bnp_count w)).1
  obtain ⟨x,mag⟩ := bo_exists w (bnp_part w (bmag_size_data w src) hr) (rc_null am_refl) hm
  obtain ⟨B,hB,au⟩ := cd_mul w ha hu
  have large := scale s i m l r u x hs ns ss ii hl mc tl left mag B au
  obtain ⟨A,mean⟩ := bcn_average_read w src hn all
  obtain ⟨R₀,_,mb⟩ := cd_mul w hm hB
  obtain ⟨Y₀,qA,_⟩ := am_total w (cd_axis w hq) A
  rcases bws_lower w data one fac hg ng hm mn hr nr all two four mag hB large mean mb qA with
    hit|⟨_,low⟩
  · exact .inl hit
  refine .inr ⟨n,hn,?_⟩
  intro ok
  obtain ⟨y,_,zu⟩ := cd_mul w hz hu
  have vy := bxy_harmonic w hs ns ss ii mn ht nt hl nl tl sc all left right two four qt qb zu
  obtain ⟨j',hj',dv⟩ := cd_mul w hd hv
  obtain ⟨l',_,nj⟩ := cd_mul w hn hj'
  exact bxy_stop w hm nm mn hq hd hz dz cc qj ka hu nu zu vy au mb qA dv nj low
    (high n r v A j' l' hn nn ok hr all triples right mean dv nj)

#print axioms bxy_force
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
