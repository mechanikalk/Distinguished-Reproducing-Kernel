import HBTransfer

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}
variable {α : Type} {I : α → Prop} {F : (α → X → Prop) → X → Prop}
variable {R : (α → X) → (α → X) → Prop} {φ ρ : α → X}
variable {N U V W B C D₁ E Y Z T L A₀ A₁ X₀ X₁ : (X × (α → X)) × (X × (α → X))}
variable {A A' B' : X × (α → X)}
variable {D₀ E₀ : X → X → Prop}
variable {S : X → Prop} {G : (X → X → Prop) → X → Prop}

variable {T₁ T₂ T₃ : X → X → X → Prop}
variable {J₀ : X → X → Prop}

/-- A live observer on the determined family is an actual eigenstate,
    and every eigenstate at this value gives such an observer. -/
theorem hb_eigen (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (total : ∀ U, HOSpace Q e o F R U → ∃ V, HOAction Q e o F R U V) (seed : HOSpace Q e o F R N)
    (ev : HMEigen Q e o F R (HMCore Q e o F R N) h U V)
    (bn : HTPair Q e o F B N x) :
    (HBLine Q e o F R N h B x ∧ ¬ SameRow Q x o) ↔
      ∃ C, HMEigen Q e o F R (HMCore Q e o F R N) h B C := by
  constructor
  · rintro ⟨line,live⟩
    obtain ⟨C,bc⟩ := total B line.1.1
    obtain ⟨test,_,_,next⟩ := hb_step w idx total seed line bc
    obtain ⟨_,uu,nu⟩ := ev.2.1
    obtain ⟨_,part⟩ := hw_part w idx (ho_valid seed) (ho_valid ev.1.1.1) uu nu
    obtain ⟨_,wn⟩ := ht_pair_total w idx part.1 (ho_valid seed)
    have rb := ho_valid line.1.1
    obtain ⟨m,bb⟩ := ht_pair_total w idx rb rb
    obtain ⟨_,_,xz,_⟩ := am_star_total w (ht_pair_axis w idx bn)
    obtain ⟨_,xx,rm⟩ := hb_pair w idx seed ev part wn line line bb xz
    refine ⟨C,⟨line.1,next.1,bc⟩,⟨m,bb,?_⟩,test⟩
    exact fun mo => aq_live w xx live (fun zo => live ((aq_star_zero w xz).mp zo))
      ((am_zero w rm).mpr (.inr mo))
  rintro ⟨C,mode⟩
  exact ⟨⟨mode.1.1,⟨mode.1.1.1,fun _ _ _ yz _ _ =>
    hm_signal w idx (hm_full w idx mode) yz⟩,bn⟩,hm_detect w idx mode bn⟩

/-- No surjectivity assumption. Every target is reached up to its
    measured row, even if the proposed relation chooses names. -/
theorem hb_onto (w : rw_marked Q e o f M D P)
    (one : HBView Q e o h r T₁) (two : HBView Q e o h s T₂)
    (fit : HBFit Q e T₁ T₂ J₀) (ru : Aligned Q e u) :
    ∃ x v, Aligned Q e x ∧ Aligned Q e v ∧ J₀ x v ∧ SameRow Q v u := by
  obtain ⟨c,rc,ec⟩ := fit.1 e am_unit
  obtain ⟨⟨_,mag,kr⟩,all⟩ := hb_force w one two fit rc ec
  have nc : ¬ SameRow Q c o := fun co =>
    (hb_positive w two).2 ((am_zero w kr).mpr (.inl ((norm_zero w mag).mpr co)))
  obtain ⟨x,xc⟩ := ap_divide w rc ru nc
  obtain ⟨v,rv,trial⟩ := fit.1 x (ad_axis w xc)
  exact ⟨x,v,ad_axis w xc,rv,trial,am_congr w (all x v (ad_axis w xc) rv trial)
    (aq_comm w xc rc) am_refl am_refl⟩

/-- Each passing relation preserves successive readings up to rows.
    The proposed next match need not be given by the same names. -/
theorem hb_shift (w : rw_marked Q e o f M D P)
    (one : HBView Q e o h r T₁) (two : HBView Q e o h s T₂)
    (fit : HBFit Q e T₁ T₂ J₀)
    (rx : Aligned Q e x) (ru : Aligned Q e u) (rv : Aligned Q e v)
    (first : J₀ x u) (next : J₀ y v) (hx : am_mul Q e o h x y) :
    am_mul Q e o h u v := by
  obtain ⟨c,rc,ec⟩ := fit.1 e am_unit
  have all := (hb_force w one two fit rc ec).2
  exact packet_commute w (all x u rx ru first) hx (all y v (am_closed w hx rx) rv next)

#print axioms hb_eigen
#print axioms hb_onto
#print axioms hb_shift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
