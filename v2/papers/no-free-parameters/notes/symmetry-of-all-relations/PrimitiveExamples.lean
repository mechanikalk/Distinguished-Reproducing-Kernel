import DomainResults
import Primitive

/-!
The old sites embed in the symmetric primitive projections of their
generated domain. A pair is incident exactly when its product vanishes.
The three failures here concern the resulting relation on the image.
-/
set_option genInjectivity false
set_option maxHeartbeats 4500000
namespace Concise.NativeIncidenceDiagram.SymmetryTest
open Joint

namespace Joint
variable {X : Type} {C : Rule X} {H : Kernel X} {Q : X → X → Prop}

/-- Incidence pulled back to the original sites. No surjectivity onto
the set of all primitive projections is assumed. -/
def onSites (p : X → Ray C H) : X → X → Prop := fun x y => Inc (p x) (p y)

structure SectionEmbedding (Q : X → X → Prop) (p : X → Ray C H) : Prop where
  by_section : ∀ x, (p x).val = sectionPoint H x
  injective : ∀ {x y}, p x = p y → x = y
  incidence : ∀ x y, Q x y ↔ Inc (p x) (p y)

theorem SectionEmbedding.recovers {p : X → Ray C H} (emb : SectionEmbedding Q p) :
    onSites p = Q :=
  funext fun x => funext fun y => propext (emb.incidence x y).symm

theorem embedding_of_sections {xs : List X} {w : Mass X}
    (fix : product xs w H H = H) (nz : ∀ x, H x x ≠ 0)
    (sep : ∀ x y, sectionPoint H y x x = H x x ↔ x = y)
    (read : ∀ x y, Q x y ↔ H x y = 0)
    (p : X → Ray (product xs w) H) (value : ∀ x, (p x).val = sectionPoint H x) :
    SectionEmbedding Q p := by
  refine ⟨value,?_,?_⟩
  · intro x y eq
    apply (sep x y).mp
    rw [← value y,← eq,value x,sectionPoint_diagonal (nz x)]
  · intro x y
    unfold Inc
    rw [value x,value y,sectionPoint_orthogonal fix (nz x) (nz y)]
    exact read x y
/-- A constant idempotent in the generated space is a further primitive
projection. Its nonzero diagonal prevents incidence with every section
projection. Being different on the diagonal witnesses strict inclusion. -/
theorem extra_constant_ray {xs : List X} {w : Mass X} (fix : product xs w H H = H)
    (assoc : AssociativeProduct xs w) (mass : Generated H (profile (fun _ => 1)))
    (p : X → Ray (product xs w) H) (emb : SectionEmbedding Q p)
    (nz : ∀ x, H x x ≠ 0) (site : X) (r : Rat) (ne : r ≠ 0)
    (diff : ∀ x, H x x ≠ r)
    (idem : product xs w (fun _ _ => r) (fun _ _ => r) = fun _ _ => r) :
    ∃ q : Ray (product xs w) H, (∀ x y, q.val x y = r) ∧
      ∀ x, q ≠ p x ∧ ¬ Inc (p x) q := by
  let R : Kernel X := fun _ _ => r
  have gen : Generated H R := by
    have eq : (fun x y => r * profile (fun _ => 1) x y) = R := by
      funext x y
      exact Rat.mul_one r
    exact eq ▸ Generated.scale r mass
  have point : sectionPoint R site = R := by
    funext x y
    change r⁻¹ * (r * r) = r
    rw [← Rat.mul_assoc,Rat.inv_mul_cancel _ ne,Rat.one_mul]
  have s := section_primitive (H := R) (i := site) idem ne
  rw [point] at s
  have a : Atom (product xs w) H R :=
    ⟨s.lift assoc fix idem (gen.supported_by fix),fun _ _ => rfl⟩
  refine ⟨⟨R,a⟩,fun _ _ => rfl,fun x => ⟨?_,?_⟩⟩
  · intro eq
    apply diff x
    rw [← sectionPoint_diagonal (nz x),← emb.by_section x,← eq]
  · intro edge
    have bad : product xs w (p x).val R x x = 0 := congrFun (congrFun edge x) x
    rw [emb.by_section x,sectionPoint_left fix gen,Rat.inv_mul_cancel _ (nz x),
      Rat.one_mul] at bad
    exact ne bad

#print axioms extra_constant_ray
end Joint

namespace Six

theorem section_nonzero (x : Pt) : K x x ≠ 0 := by
  rcases x with ⟨s,i⟩
  cases s <;> cases i <;> decide +kernel

theorem section_distinguishes (x y : Pt) :
    sectionPoint K y x x = K x x ↔ x = y := by
  rcases x with ⟨s,i⟩
  rcases y with ⟨t,j⟩
  cases s <;> cases t <;> cases i <;> cases j <;> decide +kernel

private theorem section_fix : product sites (fun _ => 1) K K = K :=
  (compose_one K).trans reproduce

def asRay (x : Pt) : Ray (canonical K).rule K :=
  ⟨sectionPoint K x,section_atom section_fix symmetric (section_nonzero x)⟩

theorem section_embedding : SectionEmbedding Q asRay :=
  embedding_of_sections section_fix section_nonzero section_distinguishes reads asRay
    (fun _ => rfl)

theorem extra_ray :
    ∃ q : Ray (canonical K).rule K, (∀ x y, q.val x y = 1/6) ∧
      ∀ x, q ≠ asRay x ∧ ¬ Inc (asRay x) q := by
  refine extra_constant_ray section_fix (associative _) mass_inside asRay section_embedding
    section_nonzero (false,Col.a) _ (by decide +kernel) ?_ ?_
  · rintro ⟨s,i⟩
    cases s <;> cases i <;> decide +kernel
  · funext x y
    change (sites.map (fun _ => (1/6 : Rat) * 1 * (1/6))).sum = 1/6
    decide +kernel

/-- The same internally regenerated domain and history support this
injection. The Boolean table itself is external in this example. -/
theorem primitive_image_failure :
    SectionEmbedding Q asRay ∧ JointTest law (onSites asRay) turn sites (canonical K) ∧
    DomainReturn (canonical K).rule K (Generated K) ∧ Generated K (profile (fun _ => 1)) ∧
    internalStep inside = inside ∧ newDomain inside = Generated K ∧
    (∀ A : Entry K, ∃ B E, (internalStep inside).rule B E = A) ∧
    (∀ n, AtStep sites inside (history sites inside n)) ∧
    ¬ Generated K (tag K) ∧ ¬ Generated K (BoolTest.indicator K) ∧
    Fork (onSites asRay) ∧ ¬ Box (onSites asRay) ∧
    (∀ x y, ¬ First (onSites asRay) x y) ∧ ∀ x y z, ¬ Third (onSites asRay) x y z := by
  rw [section_embedding.recovers]
  obtain ⟨step,domain,onto,noTag,noIndicator,one,three⟩ := all_internal
  exact ⟨section_embedding,six_test,extends_joint six_test,mass_inside,step,domain,onto,
    internal_history,noTag,noIndicator,fork,no_box,one,three⟩

#print axioms section_nonzero
#print axioms section_distinguishes
#print axioms section_embedding
#print axioms extra_ray
#print axioms primitive_image_failure
end Six

namespace BoolTest.Eight

theorem section_nonzero (x : Pt) : K x x ≠ 0 := by
  rcases x with ⟨s,u,v⟩
  cases s <;> cases u <;> cases v <;> decide +kernel

theorem section_distinguishes (x y : Pt) :
    sectionPoint K y x x = K x x ↔ x = y := by
  rcases x with ⟨s,u,v⟩
  rcases y with ⟨t,a,b⟩
  cases s <;> cases u <;> cases v <;> cases t <;> cases a <;> cases b <;> decide +kernel

private theorem section_fix : product sites (fun _ => 1) K K = K :=
  congrArg Data.k passes.fixed

def asRay (x : Pt) : Ray D.rule K :=
  ⟨sectionPoint K x,section_atom section_fix symmetric (section_nonzero x)⟩

theorem section_embedding : SectionEmbedding Q asRay :=
  embedding_of_sections section_fix section_nonzero section_distinguishes reads asRay
    (fun _ => rfl)

theorem extra_ray :
    ∃ q : Ray D.rule K, (∀ x y, q.val x y = 1/8) ∧
      ∀ x, q ≠ asRay x ∧ ¬ Inc (asRay x) q := by
  refine extra_constant_ray section_fix associative mass_inside asRay section_embedding
    section_nonzero e _ (by decide +kernel) ?_ ?_
  · rintro ⟨s,u,v⟩
    cases s <;> cases u <;> cases v <;> decide +kernel
  · funext x y
    change (sites.map (fun _ => (1/8 : Rat) * 1 * (1/8))).sum = 1/8
    decide +kernel

/-- Even the Boolean indicator is an internal relation, with the same
value as incidence of the section projections at every pair of sites. -/
theorem primitive_image_failure :
    SectionEmbedding Q asRay ∧ InternalTest (onSites asRay) ∧
    JointTest law (onSites asRay) turn sites D ∧ DomainReturn D.rule K (Generated K) ∧
    Generated K Z ∧ (∀ x y, Z x y = 1 ↔ Inc (asRay x) (asRay y)) ∧
    ¬ Generated K (tag K) ∧ internalStep inside = inside ∧
    newDomain inside = Generated K ∧ (∀ A : Entry K, ∃ B E, (internalStep inside).rule B E = A) ∧
    (∀ n, AtStep sites inside (history sites inside n)) ∧
    e ≠ f ∧ e ≠ i ∧ f ≠ i ∧ LeanPencils (onSites asRay) e f ∧ Box (onSites asRay) ∧
    ¬ Second (onSites asRay) e f i ∧ ∀ x y z, ¬ LocalBook.Pressure (onSites asRay) x y z := by
  rw [section_embedding.recovers]
  obtain ⟨joint,dom,ind,h,noTag,step,domain,onto,grid',box',two,fail⟩ := internal_obstruction
  exact ⟨section_embedding,eight_internal,joint,dom,ind,
    fun x y => (h x y).trans (section_embedding.incidence x y),noTag,step,domain,onto,
    fun n => (internal_history n).1,marks.1,marks.2.1,marks.2.2,grid',box',two,fail⟩

#print axioms section_nonzero
#print axioms section_distinguishes
#print axioms section_embedding
#print axioms extra_ray
#print axioms primitive_image_failure
end BoolTest.Eight

#print axioms Joint.SectionEmbedding.recovers
#print axioms Joint.embedding_of_sections
end Concise.NativeIncidenceDiagram.SymmetryTest
