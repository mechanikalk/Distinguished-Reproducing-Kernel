import BZcUniform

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

variable {a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ x₂ y₂ z₂ : X}
variable {F₄ G₄ H₄ : X → X → X → X → X → Prop}

variable {F₅ G₅ : X → X → X → X → X → X → Prop}

variable {C' D' t₁ s₁ i₁ j₁ u₁ v₁ : X}
variable {P₄ R₄ S₄ T₄ U₄ V₄ : X → X → X → X → X → Prop}

/-- Removing the fixed exceptions has no effect on a clean support,
    including every sub-support used in a deletion. -/
theorem bzc_clean (clean : BSpAvoid Q e o r t)
    (obs : BFsKeep Q o (BFsInside Q e o t) (BSpRough Q e o r G) n x) :
    BFsKeep Q o (BFsInside Q e o t) G n x := by
  rcases obs with ⟨inside,⟨no,_⟩|⟨_,nx⟩⟩|miss
  · exact (no (fun p hp pn => clean p hp (inside p hp pn))).elim
  · exact .inl ⟨inside,nx⟩
  exact .inr miss

theorem bzc_loss (w : rw_marked Q e o f M D P)
    (clean : BSpAvoid Q e o r t)
    (loss : BZbLoss Q e o m n e t t x j (BSpRough Q e o r G)) :
    BZbLoss Q e o m n e t t x j G := by
  intro p hp pt
  obtain ⟨pn,pe,all⟩ := loss p hp pt
  refine ⟨pn,pe,?_⟩
  intro a v ha pa ev
  obtain ⟨fresh,clear,pv,y,z,l,part,lost,yz,small,jz,pos⟩ := all a v ha pa ev
  have vt : CountDvd Q e o v t :=
    ⟨p,hp.1,aq_comm w pv (cd_axis w (count_mul w (count_one w) ha ev))⟩
  have ok : BSpAvoid Q e o r v := fun q hq qv => clean q hq (cd_trans w qv vt)
  refine ⟨fresh,clear,pv,y,z,l,bsx_scan (fun _ _ => bsx_scan
    (fun _ _ => bzc_clean ok)) part,?_,yz,small,jz,pos⟩
  refine bsx_scan (F:=BOScan Q e o (BFsKeep Q o (CountDvd Q e o p)
    (BFsKeep Q o (BFsInside Q e o t) (BSpRough Q e o r G))) o) ?_ lost
  intro i b obs
  refine bsx_scan ?_ obs
  rintro _ _ (⟨pd,read⟩|miss)
  · exact .inl ⟨pd,bzc_clean clean read⟩
  exact .inr miss

/-- The least multiplier is selected on the row omitting r. Its
    signed failure and all deletion conclusions hold on G itself. -/
def BZcFailure (Q : X → X → Prop) (e o m n k r : X) (G : X → X → Prop) : Prop :=
  ∃ t v x j d b, BZbLeast Q e o m n e t (BSpRough Q e o r G) ∧
    BSpAvoid Q e o r t ∧ rpow_at Q e o n k v ∧ Smaller Q e o v t ∧
    BOTotal Q e o (BFsKeep Q o (BFsInside Q e o t) G) n x ∧ ¬ BEBox Q e o m e n x ∧
    (SameRow Q j m ∨ IntrinsicSum Q m j o) ∧ am_mul Q e o j x d ∧ am_mul Q e o n n b ∧
    Smaller Q e o b d ∧ BZbLoss Q e o m n e t t x j G

def BZcLate (Q : X → X → Prop) (e o k r : X) (G : X → X → Prop) : Prop :=
  ∀ m, rc_count Q e o m → ∃ b, rc_count Q e o b ∧
    ∀ n x, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n →
      BOTotal Q e o (BSpRough Q e o r G) n x → ¬ BEBox Q e o m e n x →
      BZcFailure Q e o m n k r G

theorem bzc_failure (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hk : rc_count Q e o k)
    (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o)
    (all : BZcUniform Q e o k r G) : BZcLate Q e o k r G := by
  have out := bsp_rough_data w data hr nr
  intro m hm
  obtain ⟨b,hb,bound⟩ := all m hm
  refine ⟨b,hb,?_⟩
  intro n x hn nn bn full miss
  obtain ⟨t,least⟩ := bzb_least w out hm (count_one w) hn nn full miss
  have clean := bzc_least w data hr nr hn least
  obtain ⟨u,y,et,obs,bad⟩ := least.2.2.1
  have read := bzb_same_scan w (am_congr w et am_one_left am_refl am_refl) obs
  obtain ⟨v,nv,hv⟩ := bmo_pow w hn hk
  have high := (bds_bound w (.inl least.1) hv).resolve_right
    (fun tv => bad ((bound n t v y hn nn bn least.1 least.2.1 nv tv).1 read))
  obtain ⟨j,d,q,sign,jy,sq,large,loss⟩ :=
    bzb_loss w out hm (count_one w) hn nn least am_one_left read bad
  exact ⟨t,v,y,j,d,q,least,clean,nv,high,
    bsx_scan (fun _ _ => bsx_scan (fun _ _ => bzc_clean clean)) read,
    bad,sign,jy,sq,large,bzc_loss w clean loss⟩

#print axioms bzc_clean
#print axioms bzc_loss
#print axioms BZcFailure
#print axioms BZcLate
#print axioms bzc_failure
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
