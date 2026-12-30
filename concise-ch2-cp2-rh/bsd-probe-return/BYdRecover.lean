import BYdBoth
import BYdCount
import BYdSpan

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

/-- The multiplicity read from the two outputs depends on the
    actual loss i. In particular it need not equal the row depth j. -/
def BYdRecover (Q : X → X → Prop) (e o A B h i : X) (F : X → X → Prop) : Prop :=
  ∀ j G, BORepeat Q e o (BUCoeff Q e o A B h) j G →
    BVOutside Q e o fun p =>
      (BYdSmall Q e o A B p j F G ↔ BOFades Q e o (BUCoeff Q e o A B h) j) ∧
      ∀ b k, rc_count Q e o b → rc_count Q e o k →
        ∃ n u v y, rc_count Q e o n ∧ ¬ SameRow Q n o ∧ Within Q e o b n ∧
          BMvRead Q e o A B p j (fun _ _ => False) G n u ∧
          BMvRead Q e o A B p j F G n v ∧ BKAt Q e o G n p y ∧ ¬ Box Q e o y k ∧
          (∃ z, am_mul Q e o i y z ∧ IntrinsicSum Q v z u) ∧
          ∀ l z, am_mul Q e o l y z → (IntrinsicSum Q v z u ↔ SameRow Q l i)

theorem byd_recover (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (hi : rc_count Q e o i) (list : BCuList Q e o A B i F) :
    BYdRecover Q e o A B h i F := by
  have grp := an_group w
  obtain ⟨x,ix⟩ := grp.reversible.toProbeSum.total i e
  intro j G path
  obtain ⟨hj,data⟩ := bo_layer w (bu_reading w hA hB mask).1 path
  obtain ⟨s,hs,ns,_,fixed⟩ := byd_both w hA hB mask nh path (count_one w) (am_one_live w)
  refine bv_map (bv_join w (bv_keep hs ns) (bcu_loss_count w hA hB list ix)) ?_
  rintro p hp ⟨ps,m,a,r,N,pp,scan,grid,ax⟩
  have last : BARead Q e o A B p F a r := ⟨m,pp,scan⟩
  obtain ⟨l,c,d,ll,empty,ce⟩ := bv_first grid
  have first : BARead Q e o A B p (fun _ _ => False) c d := ⟨l,ll,empty⟩
  obtain ⟨q,ai⟩ := grp.reversible.toProbeSum.total a i
  have qc := grp.cancel (an_swap w (defect_assoc w ai ix ax)) (an_swap w ce) am_refl
  have ac := (ag_rows w am_refl am_refl qc).mp ai
  refine ⟨((fixed p hp ps).2.2 F a r last).symm,?_⟩
  intro b k hb hk
  obtain ⟨n,u,y,hn,nn,bn,orig,atp,big⟩ := byd_late w hA hB mask nh path hp hb hk
  obtain ⟨v,alt⟩ := (byd_supply w data hp hj last hn nn).1
  have ny : ¬ SameRow Q y o := fun yo => big
    ⟨o,rc_null am_refl,⟨k,hk,(grp.reversible.toProbeSum.zero (ra_origin w) k).1⟩,.inl yo⟩
  obtain ⟨z,iz,_⟩ := am_total w (cd_axis w hi) y
  exact ⟨n,u,v,y,hn,nn,bn,orig,alt,atp,big,
    ⟨z,iz,byd_multiple w data hp hn nn first last ac atp iz orig alt⟩,
    fun _ _ mul => byd_count w data hp hi first last ac hn nn atp ny orig alt mul⟩

#print axioms BYdRecover
#print axioms byd_recover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
