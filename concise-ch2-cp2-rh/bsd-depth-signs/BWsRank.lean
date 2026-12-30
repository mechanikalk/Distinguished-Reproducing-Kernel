import BWsRestrict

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

/-- A single selection and a fixed terminal layer. All contributing
    powers carry the same insertion tests and all earlier depths
    receive unbounded charge on just the terminal columns. -/
def BWsRun (Q : X → X → Prop) (e o A B h i : X) : Prop :=
  ∃ C F G, BORepeat Q e o (BUCoeff Q e o A B h) i G ∧
    ∀ t, rc_count Q e o t → ¬ SameRow Q t o →
      ∃ s, rc_count Q e o s ∧ ¬ SameRow Q s o ∧
        BAUnbounded Q e o (BNpOnly Q e o (BSpRough Q e o s G)) ∧
        BWsTogether Q e o (BUCoeff Q e o A B h) i G s ∧
        ∀ d x, BNpOnly Q e o (BSpRough Q e o s G) d x → Smaller Q e o x o →
          ∃ p k, CountPrime Q e o p ∧ ¬ CountDvd Q e o p t ∧ ¬ CountDvd Q e o p h ∧
            rpow_at Q e o p k d ∧ ¬ SameRow Q k o ∧ G d x ∧
            BSpSame Q e o (BUCoeff Q e o A B h) i p ∧ BPySteps Q e o A B h p i C F G

/-- Recover the chain without assuming fading. -/
theorem bws_chain (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (run : BWsRun Q e o A B h i) : BUIndependent Q e o A B i := by
  obtain ⟨C,F,G,path,all⟩ := run
  obtain ⟨s,hs,ns,mass,_,pass⟩ := all h ((bu_mask w hA hB).2 h mask).1 nh
  have src := (bo_layer w (bu_reading w hA hB mask).1 path).2
  obtain ⟨d,x,_,_,read,neg⟩ := bnp_live w (bnp_only w (bsp_rough_data w src hs ns)) mass
  obtain ⟨p,_,hp,_,ph,_,_,_,_,steps⟩ := pass d x read neg
  exact (bpy_rank w hA hB mask nh).mpr ⟨p,C,F,G,hp,ph,steps⟩

/-- Given fading, a chain supplies these tests simultaneously on
    the entire restricted negative support, at the same depth. -/
theorem bws_rank (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (fades : BOFades Q e o (BUCoeff Q e o A B h) i) :
    BUIndependent Q e o A B i ↔ BWsRun Q e o A B h i := by
  refine ⟨?_,bws_chain w hA hB mask nh⟩
  rintro ⟨C,chain⟩
  obtain ⟨F,pick⟩ := bv_pick chain
  obtain ⟨G,path,good⟩ := bpy_steps w hA hB mask nh pick
  have data := (bu_reading w hA hB mask).1
  have same : BOAgree Q e o (BUCoeff Q e o A B h) (BUCoeff Q e o A B h) :=
    fun n _ _ hn nn => data.2.2 n n _ _ hn nn am_refl
  have thin := (bo_replace w data data same path am_refl).mp fades
  refine ⟨C,F,G,path,?_⟩
  intro t ht nt
  obtain ⟨s,hs,ns,tests,mass,common⟩ := bws_restrict w hA hB mask nh path thin good ht nt
  refine ⟨s,hs,ns,mass,common,?_⟩
  intro d x read neg
  obtain ⟨p,k,hp,miss,pow,nk,dx,samep⟩ :=
    bnp_support w data (bu_start am_refl am_refl) path read neg
  obtain ⟨pt,ph,steps⟩ := tests p hp miss
  exact ⟨p,k,hp,pt,ph,pow,nk,dx,samep,steps⟩

#print axioms BWsRun
#print axioms bws_chain
#print axioms bws_rank
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
