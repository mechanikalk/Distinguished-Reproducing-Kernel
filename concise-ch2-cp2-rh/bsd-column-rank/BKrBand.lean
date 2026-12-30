import BKrPack
import BCdDirect
import BWyTransferCut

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

/-- For two layers, use the same endpoint and exclusion for the lower
    and upper bounds on the signed change. -/
def BKrBand (Q : X → X → Prop) (e o : X) (G H : X → X → Prop) (t g k : X) : Prop :=
  ∀ n x y p, rc_count Q e o n →
    BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t G))) n x →
    BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t (BODiv Q e o H)))) n y →
    BOTotal Q e o (BODiv Q e o (BPgUnit Q e o t)) n p →
    (∀ u v z, am_mul Q e o g x u → am_mul Q e o g y v →
      IntrinsicSum Q u p z → Within Q e o z v) ∧
    (∀ u z, am_mul Q e o k p u → IntrinsicSum Q x u z → Within Q e o y z)

def BKrBounds (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →
    ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
    ∃ g k s, rc_count Q e o g ∧ ¬ SameRow Q g o ∧ rc_count Q e o k ∧ ¬ SameRow Q k o ∧
      rc_count Q e o s ∧ ¬ SameRow Q s o ∧
      ∀ t, rc_count Q e o t → ¬ SameRow Q t o → CountDvd Q e o s t →
        BKrBand Q e o G G t g k ∧
        (∀ k, rc_count Q e o k → ∃ b, rc_count Q e o b ∧
      ∀ n x y u z p, rc_count Q e o n → Within Q e o b n →
        BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t G))) n x →
        BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t (BODiv Q e o G)))) n y →
        am_mul Q e o n n u → am_mul Q e o k u z → IntrinsicSum Q x z p → Within Q e o p y)

theorem bkr_bounds (w : rw_marked Q e o f M D P) : BKrBounds Q e o := by
  intro A B h hA hB mask nh i G path
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨g,b,hg,ng,hb,nb,low⟩ := bcd_drift w A B h hA hB mask nh i G path
  obtain ⟨a,s,ha,_,as',c,hc,nc,save⟩ := bcd_save w hA hB mask nh path
  obtain ⟨u,hu,bc⟩ := cd_mul w hb hc
  obtain ⟨j,ij⟩ := plus i e
  have hj := rc_succ (bo_layer w (bu_reading w hA hB mask).1 path).1 ij
  obtain ⟨r,d,q,two,hr,cut,rj,hq,nq,uq,big⟩ :=
    bwy_transfer_cut w hA hB mask nh hj hu (aq_live w bc nb nc)
  obtain ⟨μ,ss⟩ := plus s s
  obtain ⟨ν,Ss⟩ := plus μ s
  obtain ⟨k,Te⟩ := plus ν e
  have hs := rc_succ ha as'
  have hν := count_add w (count_add w hs hs ss) hs Ss
  refine ⟨g,k,q,hg,ng,rc_succ hν Te,roc_live w hν Te,hq,nq,?_⟩
  intro t ht nt qt
  have ut := cd_trans w uq qt
  have bt := cd_trans w ⟨c,hc,bc⟩ ut
  refine ⟨?_,(low t ht nt bt).2⟩
  intro n x y p hn first last unit
  have ct := cd_trans w ⟨b,hb,aq_comm w bc (cd_axis w hc)⟩ ut
  have good : BKrGood Q e o h G j a s t := by
    intro P hP miss
    obtain ⟨keep,d',hd',_,dd⟩ := big P hP (fun div => miss (cd_trans w div qt))
    refine ⟨keep,?_,save P hP (fun div => miss (cd_trans w div ct))⟩
    intro e' jj
    have de := am_congr w rj ((ri_double w two).mpr jj) am_refl am_refl
    exact ⟨d',hd',(ag_rows w de am_refl am_refl).mp dd⟩
  exact ⟨fun u v z => (low t ht nt bt).1 n x y p u v z hn first last unit,
    fun _ _ => bkr_bound w hA hB mask path hr cut ij ht nt ha as' good ss Ss Te hn first last unit⟩

#print axioms BKrBand
#print axioms BKrBounds
#print axioms bkr_bounds
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
