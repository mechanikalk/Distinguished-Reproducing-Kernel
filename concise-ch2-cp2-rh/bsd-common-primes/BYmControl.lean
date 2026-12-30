import BYmGain
import BYlTail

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

/-- The whole allowance for i copies of each column at this endpoint.
    The signs need not agree with one another or persist to a later n. -/
def BYmError (Q : X → X → Prop) (e o : X) (G : X → X → Prop) (i n t : X) : Prop :=
  ∃ r v l, BYlCut Q e o n r ∧ BYmMass Q e o G n r n v ∧ am_mul Q e o i v l ∧ Box Q e o t l

theorem bym_whole (w : rw_marked Q e o f M D P) (err : BYmError Q e o G i n t) :
    Whole Q e o t := by
  obtain ⟨_,_,_,_,_,_,d,hd,_,eq|neg⟩ := err
  · exact .inl (count_move w hd (am_rev eq))
  exact whole_neg w (.inl hd) neg

theorem bym_error (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hi : rc_count Q e o i) (hn : rc_count Q e o n) (cut : BYlCut Q e o n r)
    (part : BYlPart Q e o G n r u) (iu : am_mul Q e o i u t) :
    BYmError Q e o G i n t := by
  obtain ⟨hr,_,_,_,_,_,rr,nz,_⟩ := byl_cut w hn cut
  obtain ⟨x,v,other,mass,box⟩ := byl_packet w data hr rr hn nz
  obtain ⟨l,iv,_⟩ := am_total w (cd_axis w hi) v
  exact ⟨r,v,l,cut,mass,iv,bq_box_mul w (be_self w hi)
    (bo_box w (byl_same w data hr rr hn nz other part) box) iu iv⟩

/-- The same threshold works for all rows and earlier bounds. -/
theorem bym_control (w : rw_marked Q e o f M D P)
    (hi : rc_count Q e o i) (hp : rc_count Q e o p) (np : ¬ SameRow Q p o) :
    ∃ b, rc_count Q e o b ∧ ∀ G, BOData Q e o G →
      ∀ n m k j t, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n →
        rc_count Q e o m → rc_count Q e o k → am_mul Q e o p m j →
        (∀ d u, rc_count Q e o d → ¬ SameRow Q d o → Smaller Q e o d n →
          BOTotal Q e o G d u → BEBox Q e o m k d u) →
        BYmError Q e o G i n t → BEBox Q e o j k n t := by
  obtain ⟨a,ia⟩ := (an_group w).reversible.toProbeSum.total i e
  have ha := rc_succ hi ia
  obtain ⟨q,hq,ap⟩ := cd_mul w ha hp
  obtain ⟨b,hb,gain⟩ := bym_gain w hq (aq_live w ap (roc_live w hi ia) np)
  refine ⟨b,hb,?_⟩
  rintro G data n m k j t hn nn bn hm hk pm test ⟨r,v,l,cut,mass,iv,box⟩
  have hj := count_mul w hp hm pm
  have hv := bsz_div_scan w (fun _ _ _ _ term => term.1) mass
  obtain ⟨z,_,aj⟩ := cd_mul w ha hj
  obtain ⟨d,_,av⟩ := cd_mul w ha hv
  have save := gain G data n r m k z v hn nn bn cut hm hk (am_compose w ap pm aj) test mass
  have ld := be_mono w hv (show Within Q e o i a from ⟨e,count_one w,ia⟩)
    (aq_comm w iv (cd_axis w hv)) (aq_comm w av (cd_axis w hv))
  obtain ⟨x,s,y,jd,sq,ks,fit⟩ := be_factor w hj aj av save
  obtain ⟨u,jt,_⟩ := am_total w (cd_axis w hj) t
  exact ⟨u,s,y,jt,sq,ks,be_extent w (bk_upper w fit)
    (bq_box_mul w (be_self w hj) (be_extent w ld box) jt jd)⟩

#print axioms BYmError
#print axioms bym_whole
#print axioms bym_error
#print axioms bym_control
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
