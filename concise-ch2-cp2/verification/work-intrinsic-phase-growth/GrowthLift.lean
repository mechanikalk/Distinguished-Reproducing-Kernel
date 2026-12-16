import GrowthRay
import GrowthTransport

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.PhaseGrowth
open ClaudeModel ClaudeModel.Fld ClaudeModel.CycleForms
variable {F X : Type} [Fld F]

/-- Every comparison symmetry is tested on all ordered pairs. The
    reversed case makes a single global swap of inputs. -/
def Preserves (K : X → X → X) (g : X → X) :=
  (∀ z, ∃ w, g w=z) ∧
  ((∀ a b, K (g a) (g b) = K a b) ∨ (∀ a b, K (g a) (g b) = K b a))

/-- Read a diagonal label back at a point retaining the symmetries
    of that label. This test names no origin, axis or partner. -/
def DiagonalLift (K : X → X → X) :=
  ∀ x, ∃ y, K y y = K x x ∧
    ∀ g, Preserves K g → g (K x x) = K x x → g y = y

theorem reverse_tables (x y : Pt F) :
    compactPoint (x.1†,x.2†) (y.1†,y.2†) = compactPoint y x ∧
    negPoint (x.1†,x.2†) (y.1†,y.2†) = negPoint y x :=
  ray_tables (by fring [h])

theorem reverse_negative (g : Pt F → Pt F) (onto : ∀ z, ∃ w, g w=z)
    (rev : ∀ a b, compactPoint (g a) (g b) = compactPoint b a) (x y : Pt F) :
    negPoint (g x) (g y) = negPoint y x := by
  let j := fun x : Pt F => (x.1†,x.2†)
  have inv (u) : j (j u)=u := pair_eq (cjJ _) (cjJ _)
  have sur : ∀ z, ∃ w, g (j w)=z := by
    intro z
    obtain ⟨u,rfl⟩ := onto z
    exact ⟨j u,congrArg g (inv u)⟩
  have keep (a b) : compactPoint (g (j a)) (g (j b)) = compactPoint a b :=
    (rev _ _).trans (reverse_tables b a).1
  have v := transport_negative (fun u => g (j u)) sur keep (j x) (j y)
  rw [inv,inv] at v
  exact v.trans (reverse_tables x y).2

theorem one_table (x y : Pt F) :
    (∀ g, Preserves compactPoint g → g x=x → g y=y) ↔
      StableAt compactPoint negPoint x y := by
  constructor
  · intro test g onto gx pair
    exact test g ⟨onto,pair.imp (fun p a b => (p a b).1) (fun p a b => (p a b).1)⟩ gx
  rintro st g ⟨onto,p⟩ gx
  apply st g onto gx
  rcases p with keep|rev
  · exact .inl (fun x y => ⟨keep x y,transport_negative g onto keep x y⟩)
  exact .inr (fun x y => ⟨rev x y,reverse_negative g onto rev x y⟩)

theorem diag_iff (x y : Pt F) :
    compactPoint x x = compactPoint y y ↔ h x x = h y y := by
  constructor
  · intro eq
    have fix (v : Pt F) : (𝟙+h v v)† = 𝟙+h v v := by rw [cjA,cj1,read_diag_fixed]
    exact add_cancel (fixed_cube (fix x) (fix y) (congrArg Prod.fst eq))
  exact fun eq => (ray_tables eq).1

theorem diagonal_value (x : Pt F) :
    ∃ a : F, a†=a ∧ a≠𝟘 ∧ compactPoint x x = (a,𝟘) := by
  have n := read_diag_positive x
  refine ⟨cu (𝟙+h x x),?_,mul_ne (mul_ne n n) n,rfl⟩
  unfold cu
  rw [cjM,cjM,cjA,cj1,read_diag_fixed]

theorem lift_iff (F : Type) [Fld F] :
    DiagonalLift (compactPoint (F:=F)) ↔ StableReturn (compactPoint (F:=F)) negPoint := by
  refine Iff.trans ?_ (stable_iff F).symm
  constructor
  · intro lift z
    let x := (z,(𝟘 : F))
    obtain ⟨y,eq,all⟩ := lift x
    obtain ⟨a,fa,_,d⟩ := diagonal_value x
    obtain ⟨b,fb,p⟩ := stable_scalar ((one_table _ _).mp all)
    rw [d] at p
    have val := (diag_iff _ _).mp eq
    have ax : x=(z,𝟘) := rfl
    have shape : y = (b*a,𝟘) := p.trans (pair_eq rfl (mul_zero _))
    refine ⟨b*a,by rw [cjM,fb,fa],?_⟩
    rw [shape,ax] at val
    have q (u : F) : h (u,𝟘) (u,𝟘) = u*u† := by fring [h]
    rw [q,q,cjM,fb,fa] at val
    exact val
  intro roots x
  obtain ⟨z,hz⟩ := norm_witness x
  obtain ⟨b,fb,b2⟩ := roots z
  obtain ⟨a,fa,na,d⟩ := diagonal_value x
  refine ⟨(b,𝟘),(diag_iff _ _).mpr ?_,(one_table _ _).mpr ?_⟩
  · have eq : h (b,𝟘) (b,𝟘) = b*b† := by fring [h]
    rw [eq,fb,b2,hz]
  rw [d]
  apply ray_iff.mpr
  refine ⟨b*Fld.inv a,by rw [cjM,fb,self_conj_inv fa (mulI na)],?_⟩
  have value : b*Fld.inv a*a=b := by rw [mulA,mulC (Fld.inv a),mulI na,mul1]
  exact pair_eq value.symm (mul_zero _).symm

#print axioms Preserves
#print axioms DiagonalLift
#print axioms reverse_tables
#print axioms reverse_negative
#print axioms one_table
#print axioms diag_iff
#print axioms diagonal_value
#print axioms lift_iff
end Concise.FieldModel.PhaseGrowth
