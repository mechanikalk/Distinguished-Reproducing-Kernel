import RayModels

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 15000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.SectionGram
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast
variable {F : Type} [Fld F] {d q p : F}

/-- Coefficients in the two sections A = k_o, B = k_z. Their Gram
    entries are 1,1,1,d. The two sections may coincide at the origin. -/
def secGram (d : F) (u v : Pt F) : F :=
  (u.1 + u.2)*v.1† + (u.1 + d*u.2)*v.2†

/-- The sum of the two orthogonal projections, with q the reciprocal
    diagonal of the second section. No square root enters its definition. -/
def stepSum (q : F) (v : Pt F) : Pt F := (v.1 + v.2,q*v.1 + v.2)

/-- The same action with its identity term removed. -/
def stepShift (q : F) (v : Pt F) : Pt F := (v.2,q*v.1)

/-- Each summand lies on its own section, and the residual is orthogonal
    to that section. The coefficients are read directly from the Gram data. -/
theorem section_projections (inv : d*q = 𝟙) (v : Pt F) :
    let x := secGram d v pe
    let y := q * secGram d v pf
    stepSum q v = (x,y) ∧
    secGram d (v.1 + -x,v.2) pe = 𝟘 ∧ secGram d (v.1,v.2 + -y) pf = 𝟘 := by
  have l : secGram d v pe = v.1 + v.2 := by xring [secGram,pe]
  have r : q * secGram d v pf = q*v.1 + v.2 := by
    calc
      _ = q*v.1 + (d*q)*v.2 := by xring [secGram,pf]
      _ = _ := by rw [inv,one_mul]
  dsimp only
  rw [l,r]
  refine ⟨rfl,?_,?_⟩
  · xring [secGram,pe]
  calc
    _ = v.1 + -((d*q)*v.1) := by xring [secGram,pf]
    _ = _ := by rw [inv,one_mul,addN]

theorem section_swap (hd : d† = d) (v w : Pt F) :
    (secGram d v w)† = secGram d w v := by
  unfold secGram
  rw [cjA,cjM,cjM,cjA,cjA,cjM,hd]
  xring

theorem section_shifted (inv : d*q = 𝟙) (v w : Pt F) :
    secGram d (stepShift q v) w = (v.2 + q*v.1)*w.1† + (v.2 + v.1)*w.2† := by
  dsimp only [secGram,stepShift]
  rw [← mulA d q,inv,one_mul]

theorem section_adjoint (hd : d† = d) (inv : d*q = 𝟙) (v w : Pt F) :
    secGram d (stepShift q v) w = secGram d v (stepShift q w) := by
  rw [← section_swap hd (stepShift q w) v,section_shifted inv,section_shifted inv]
  rw [cjA,cjM,cjA,cjM,self_conj_inv hd inv]
  xring

theorem section_square (q : F) (v : Pt F) :
    stepShift q (stepShift q v) = sm q v := rfl

theorem section_twice (hd : d† = d) (inv : d*q = 𝟙) (v w : Pt F) :
    secGram d (stepShift q v) (stepShift q w) = q * secGram d v w := by
  rw [← section_adjoint hd inv,section_square]
  xring [secGram,sm]

theorem section_add_left (d q : F) (v w : Pt F) :
    secGram d (stepSum q v) w = secGram d v w + secGram d (stepShift q v) w := by
  xring [secGram,stepSum,stepShift]

theorem section_add_right (d q : F) (v w : Pt F) :
    secGram d v (stepSum q w) = secGram d v w + secGram d v (stepShift q w) := by
  xring [secGram,stepSum,stepShift]

theorem section_norm_update (hd : d† = d) (inv : d*q = 𝟙) (v : Pt F) :
    secGram d (stepSum q v) (stepSum q v) =
      (𝟙+q)*secGram d v v + two*secGram d (stepShift q v) v := by
  rw [section_add_left,section_add_right,section_add_right,section_twice hd inv,
    ← section_adjoint hd inv]
  xring [two]

theorem section_moment_update (hd : d† = d) (inv : d*q = 𝟙) (v : Pt F) :
    secGram d (stepShift q (stepSum q v)) (stepSum q v) =
      (𝟙+q)*secGram d (stepShift q v) v + two*q*secGram d v v := by
  rw [section_add_right,section_twice hd inv,section_adjoint hd inv,section_add_left,
    section_twice hd inv,section_add_left,← section_adjoint hd inv]
  xring [two]

#print axioms secGram
#print axioms stepSum
#print axioms stepShift
#print axioms section_projections
#print axioms section_swap
#print axioms section_shifted
#print axioms section_adjoint
#print axioms section_square
#print axioms section_twice
#print axioms section_add_left
#print axioms section_add_right
#print axioms section_norm_update
#print axioms section_moment_update
end Concise.FieldModel.SectionGram
