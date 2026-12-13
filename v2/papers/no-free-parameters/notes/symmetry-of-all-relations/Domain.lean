import Dyads
import JointResults

/-!
Start with the section generators, not a list of admitted tables.
Show equality of the resulting space with the largest space on which
the kernel is a two-sided unit. The domain can itself be returned as
the exact image of all products of its members.
-/
set_option genInjectivity false
namespace Concise.NativeIncidenceDiagram.SymmetryTest.Joint
variable {X : Type} {xs : List X} {w : Mass X} {H A B : Kernel X} {C : Rule X}

abbrev Domain (X : Type) := Kernel X → Prop

def outputs (C : Rule X) (S : Domain X) : Domain X :=
  fun F => ∃ A B, S A ∧ S B ∧ C A B = F

def project (C : Rule X) (H A : Kernel X) : Kernel X := C (C H A) H

theorem generated_iff_image (fix : product xs w H H = H) :
    Generated H A ↔ ∃ B, project (product xs w) H B = A := by
  constructor
  · intro h
    obtain ⟨l,r⟩ := h.supported_by fix
    exact ⟨A,by unfold project; rw [l,r]⟩
  · rintro ⟨B,rfl⟩
    exact generated_sandwich xs w H B

theorem generated_iff_fixed (fix : product xs w H H = H) :
    Generated H A ↔ project (product xs w) H A = A := by
  constructor
  · intro h
    obtain ⟨l,r⟩ := h.supported_by fix
    unfold project
    rw [l,r]
  · exact fun eq => (generated_iff_image fix).mpr ⟨A,eq⟩

/-- Return of the whole domain. The last condition checks the reconstructed
operation only on admissible inputs. -/
structure DomainReturn (C : Rule X) (H : Kernel X) (S : Domain X) : Prop where
  generated : S = Generated H
  maximal : ∀ A, S A ↔ supported C H A
  includes : S H
  closed : ∀ A B, S A → S B → S (C A B)
  onto : outputs C S = S
  recomputed : Generated (C H H) = S
  law : ∀ A B, S A → S B → insert C H A B = C A B

/-- For associative finite products, idempotence is both necessary and
sufficient. In particular, requiring all outputs to regenerate the domain
adds no restriction on the choice of an idempotent kernel. -/
theorem domain_iff (assoc : ∀ A B E, product xs w (product xs w A B) E =
    product xs w A (product xs w B E)) :
    DomainReturn (product xs w) H (Generated H) ↔ product xs w H H = H := by
  constructor
  · intro d
    exact ((d.maximal H).mp d.includes).1
  · intro fix
    have mem : Generated H H := (generated_iff_supported fix).mpr ⟨fix,fix⟩
    have cl : ∀ A B, Generated H A → Generated H B → Generated H (product xs w A B) :=
      fun _ _ a b => (generated_iff_supported fix).mpr
        (supported_product assoc (a.supported_by fix) (b.supported_by fix))
    refine ⟨rfl,fun _ => generated_iff_supported fix,mem,cl,?_,congrArg Generated fix,
      fun _ B a _ => supported_insert (a.supported_by fix) B⟩
    funext A
    apply propext
    constructor
    · rintro ⟨U,V,u,v,rfl⟩
      exact cl _ _ u v
    · exact fun a => ⟨H,A,mem,a,(a.supported_by fix).1⟩

/-- Any proposed subdomain of tables reproduced on both sides is contained
in this one. Including all section products and their linear combinations
then forces equality in the other direction as well. -/
theorem unique_domain {S : Domain X} (d : DomainReturn C H (Generated H))
    (kept : ∀ A, S A → supported C H A)
    (z : S (fun _ _ => 0)) (sec : ∀ i j, S (dyad H i j))
    (add : ∀ A B, S A → S B → S (fun x y => A x y + B x y))
    (scale : ∀ (r : Rat) A, S A → S (fun x y => r * A x y)) : S = Generated H := by
  funext A
  apply propext
  refine ⟨fun a => (d.maximal A).mpr (kept A a),?_⟩
  intro h
  induction h with
  | zero => exact z
  | «section» i j => exact sec i j
  | add _ _ a b => exact add _ _ a b
  | scale r _ a => exact scale r _ a

/-- Relabeling the sites transports precisely the same admissible domain. -/
theorem relabel {g : X → X} (d : DomainReturn C H (Generated H))
    (p : Perm g) (sym : Preserves H g)
    (comp : ∀ A B, pull g (C A B) = C (pull g A) (pull g B)) :
    Generated H (pull g A) ↔ Generated H A := by
  have hh : pull g H = H := funext fun x => funext fun y => sym x y
  have eq {P Q : Kernel X} : pull g P = pull g Q ↔ P = Q := by
    refine ⟨fun h => ?_,congrArg (pull g)⟩
    funext x y
    obtain ⟨i,rfl⟩ := p.onto x
    obtain ⟨j,rfl⟩ := p.onto y
    exact congrFun (congrFun h i) j
  rw [d.maximal,d.maximal]
  unfold supported
  have l := comp H A
  have r := comp A H
  rw [hh] at l r
  rw [← l,← r,eq,eq]

theorem extends_joint {L : Law X} {Q : X → X → Prop} {j : X → X} {D : Data X}
    (test : JointTest L Q j xs D) : DomainReturn D.rule D.k (Generated D.k) := by
  have fix : D.rule D.k D.k = D.k := congrArg Data.k test.fixed
  have assoc := test.assoc
  rw [test.uses] at fix assoc ⊢
  exact (domain_iff assoc).mpr fix

theorem stable_joint {L : Law X} {Q : X → X → Prop} {j : X → X} {D : Data X}
    (test : JointTest L Q j xs D) {g : X → X} (p : Perm g) (s : L g) :
    Generated D.k (pull g A) ↔ Generated D.k A :=
  relabel (extends_joint test) p ((test.datum.exact _ p).mp s) (test.transport _ p s).2

def WithDomain (Q : X → X → Prop) :=
  ∃ L j xs D, JointTest L Q j xs D ∧ DomainReturn D.rule D.k (Generated D.k) ∧
    ∀ g, Perm g → L g → ∀ A, Generated D.k (pull g A) ↔ Generated D.k A

theorem with_domain_iff {Q : X → X → Prop} : WithDomain Q ↔ JointlyRealized Q := by
  constructor
  · rintro ⟨L,j,ys,D,t,_⟩
    exact ⟨L,j,ys,D,t⟩
  · rintro ⟨L,j,ys,D,t⟩
    exact ⟨L,j,ys,D,t,extends_joint t,fun _ p h _ => stable_joint t p h⟩

theorem failures_on_domain :
    (WithDomain Six.Q ∧ (∀ e f, ¬ First Six.Q e f) ∧ ∀ e f i, ¬ Third Six.Q e f i) ∧
    (WithDomain Four.Q ∧ ¬ Second Four.Q Four.e Four.f Four.i) :=
  ⟨⟨with_domain_iff.mpr six_passes,Six.fails_first,Six.fails_third⟩,
    ⟨with_domain_iff.mpr Four.passes,Four.fails_second _⟩⟩

theorem not_derivable_on_domain :
    ¬ (∀ (Y : Type) (R : Y → Y → Prop), WithDomain R → ∃ e f i, LocalBook.Pressure R e f i) :=
  fun h => not_derivable_joint (fun Y R a => h Y R (with_domain_iff.mpr a))

#print axioms generated_iff_image
#print axioms generated_iff_fixed
#print axioms domain_iff
#print axioms unique_domain
#print axioms relabel
#print axioms extends_joint
#print axioms stable_joint
#print axioms with_domain_iff
#print axioms failures_on_domain
#print axioms not_derivable_on_domain
end Concise.NativeIncidenceDiagram.SymmetryTest.Joint
