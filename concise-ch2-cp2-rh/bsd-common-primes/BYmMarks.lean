import BYlMarks
import BQrBalance
import BOIndex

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

/-- One fixed reading at two supplies the depth to every recovered
    grid. The outer coefficient remains the original one at every prime. -/
def BYmMarks (Q : X → X → Prop) (e o f : X) (K L : X → X → X → Prop)
    (A B h : X) (G : X → X → Prop) : Prop :=
  ∃ t d C H b, IntrinsicSum Q e e t ∧ G t d ∧ rc_count Q e o b ∧
    ∀ n r, rc_count Q e o n → Within Q e o b n → BYlCut Q e o n r →
      Within Q e o t r ∧
      ∀ p a, CountPrime Q e o p → ¬ Within Q e o p r → Within Q e o p n →
        BUCoeff Q e o A B h p a →
        ¬ CountDvd Q e o p h ∧
        ∃ m y s v, am_mul Q e o p p m ∧ BGdPath Q e o f K L A B p m C H ∧
          CountRead Q e o (BVLeft Q e o A B p H) m y s ∧
          IntrinsicSum Q a d v ∧ IntrinsicSum Q v y p

theorem bym_marks (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
    BUIndependent Q e o A B i ↔ BYmMarks Q e o f K L A B h G := by
  refine (byl_marks w sol ee kc lc hA hB mask nh path).trans ?_
  obtain ⟨_,⟨t,two,prime,ph⟩,_⟩ := (bu_mask w hA hB).2 h mask
  have blank : BUCoeff Q e o A B h t o := bu_at w prime (.inl ⟨ph,am_refl⟩) (am_null w)
  have one : BUCoeff Q e o A B h e e := bu_start am_refl am_refl
  have src := (bu_reading w hA hB mask).1
  have data := (bo_layer w src path).2
  obtain ⟨unit,d,td,di⟩ := bo_index w two one blank path
  have wt := bl_data w data
  have ret := bl_reproduce w data unit
  constructor
  · rintro ⟨C,H,b,hb,all⟩
    obtain ⟨l,hl,range⟩ := byl_range w prime.1
    obtain ⟨g,hg,both⟩ := bb_middle_after w hb hl
    refine ⟨t,d,C,H,g,two,td,hg,?_⟩
    intro n r hn gn cut
    obtain ⟨bn,ln,_⟩ := both n gn
    obtain ⟨_,_,tr⟩ := cd_mul w prime.1 (byl_cut w hn cut).1
    refine ⟨(range n r _ hn ln cut tr).1,?_⟩
    intro p a hp large pn pa
    obtain ⟨x,px⟩ := wt.1 p hp.1 hp.2.1
    obtain ⟨v,pv⟩ := data.1 p hp.1 hp.2.1
    obtain ⟨live,m,y,s,pp,order,read,yx⟩ := all n r hn bn cut p x hp large pn px
    exact ⟨live,m,y,s,v,pp,order,read,
      (ag_rows w am_refl di am_refl).mpr (bo_prime w src one path hp pa pv),
      (ag_rows w am_refl yx am_refl).mpr (bl_prime w data unit wt ret hp pv px)⟩
  rintro ⟨u,j,C,H,b,pair,uj,hb,all⟩
  have jd := am_rev (data.2.2 t u d j prime.1 prime.2.1 ((an_group w).single two pair) td uj)
  refine ⟨C,H,b,hb,?_⟩
  intro n r hn bn cut p x hp large pn px
  obtain ⟨a,pa⟩ := src.1 p hp.1 hp.2.1
  obtain ⟨v,pv⟩ := data.1 p hp.1 hp.2.1
  obtain ⟨live,m,y,s,z,pp,order,read,aj,zy⟩ := (all n r hn bn cut).2 p a hp large pn pa
  have zv := (an_group w).single ((ag_rows w am_refl (am_trans jd di) am_refl).mp aj)
    (bo_prime w src one path hp pa pv)
  exact ⟨live,m,y,s,pp,order,read,(an_group w).cancel ((ag_rows w zv am_refl am_refl).mp zy)
    (bl_prime w data unit wt ret hp pv px) am_refl⟩

#print axioms BYmMarks
#print axioms bym_marks
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
