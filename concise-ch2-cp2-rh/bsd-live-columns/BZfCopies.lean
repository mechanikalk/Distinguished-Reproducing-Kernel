import BZfHit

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

/-- Read the multiplicity against the signed stride. The depth i
    of both observations is fixed independently of the multiplier s. -/
def BZfCopies (Q : X → X → Prop) (e o A B p i n : X) (F G : X → X → Prop) (s : X) : Prop :=
  ∃ a b y d, BMvRead Q e o A B p i (fun _ _ => False) G n a ∧
    BMvRead Q e o A B p i F G n b ∧ BKAt Q e o G n p y ∧
    am_mul Q e o s y d ∧ IntrinsicSum Q b d a

/-- One exception product for the whole list works at every depth,
    endpoint and data row whose stride total is nonzero. -/
theorem bzf_copies (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (list : BCuList Q e o A B s F) :
    BVOutside Q e o (fun p => ∀ i n H, rc_count Q e o i →
      rc_count Q e o n → ¬ SameRow Q n o → BOData Q e o H →
      (∀ y, BKAt Q e o H n p y → ¬ SameRow Q y o) →
      ∀ b, BZfCopies Q e o A B p i n F H b ↔ SameRow Q b s) := by
  have hs := bsg_length list
  refine bv_map (bcu_loss w hA hB list) ?_
  intro p hp loss
  obtain ⟨N,grid,_⟩ := bu_count w hA hB hp
  obtain ⟨m,a,r,pp,scan,ae⟩ := bv_first grid
  have base : BARead Q e o A B p (fun _ _ => False) a r := ⟨m,pp,scan⟩
  obtain ⟨_,⟨l,c,d,pl,rest,ce⟩,rs⟩ := loss N grid
  have obs : BARead Q e o A B p F c d := ⟨l,pl,rest⟩
  have grp := an_group w
  obtain ⟨_,cs⟩ := grp.reversible.toProbeSum.total c s
  have ta := grp.cancel (an_swap w (bp_swap w ce rs cs)) (an_swap w ae) am_refl
  have total := (ag_rows w am_refl am_refl ta).mp cs
  intro i n H hi hn nn data live b
  constructor
  · rintro ⟨u,v,y,z,orig,marked,atp,byz,vz⟩
    exact (byd_count w data hp hs base obs total hn nn atp (live y atp) orig marked byz).mp vz
  intro bs
  obtain ⟨u,orig⟩ := (byd_supply w data hp hi base hn nn).1
  obtain ⟨v,marked⟩ := (byd_supply w data hp hi obs hn nn).1
  obtain ⟨y,atp⟩ := (bk_at_data w data hn).1 p hp.1 hp.2.1
  obtain ⟨z,sy,_⟩ := am_total w (cd_axis w hs) y
  exact ⟨u,v,y,z,orig,marked,atp,am_move w sy (am_rev bs) am_refl am_refl,
    byd_multiple w data hp hn nn base obs total atp sy orig marked⟩

/-- A single comparison for the union measures the count remaining
    after subtracting the actual intersection from the sum of lengths. -/
theorem bzf_union (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (first : BCuList Q e o A B j F) (second : BCuList Q e o A B l R)
    (sum : IntrinsicSum Q j l i) :
    ∃ s q J, IntrinsicSum Q s q i ∧ BCuList Q e o A B q J ∧
      (∀ x y, J x y ↔ F x y ∧ R x y) ∧
      (SameRow Q q o ↔ ∀ x y, F x y → ¬ R x y) ∧
      BVOutside Q e o (fun p => ∀ n H, rc_count Q e o n → ¬ SameRow Q n o →
        BOData Q e o H → (∀ y, BKAt Q e o H n p y → ¬ SameRow Q y o) →
        ∀ b, BZfCopies Q e o A B p i n (fun x y => F x y ∨ R x y) H b ↔ SameRow Q b s) := by
  obtain ⟨s,q,I,J,all,both,un,meet,sq,apart⟩ := byy_pair w first second sum
  have hi := count_add w (bsg_length first) (bsg_length second) sum
  refine ⟨s,q,J,sq,both,meet,apart,bv_map (bzf_copies w hA hB all) ?_⟩
  intro p _ test n H hn nn data live b
  have cmp := test i n H hi hn nn data live b
  constructor
  · rintro ⟨u,v,y,z,orig,marked,rest⟩
    exact cmp.mp ⟨u,v,y,z,orig,byy_move (fun x y => (un x y).symm) marked,rest⟩
  intro bs
  obtain ⟨u,v,y,z,orig,marked,rest⟩ := cmp.mpr bs
  exact ⟨u,v,y,z,orig,byy_move un marked,rest⟩

#print axioms BZfCopies
#print axioms bzf_copies
#print axioms bzf_union
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
