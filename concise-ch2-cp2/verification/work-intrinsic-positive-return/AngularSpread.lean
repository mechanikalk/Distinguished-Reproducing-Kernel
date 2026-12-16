import AngularReadCases

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.AngularRead
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast ClaudeModel.SixPhase
variable {F : Type} [Fld F] {S : F → Prop} {L : (F → F) → F} {x y z : F}

/-- Squared trace of the relative direction. On unit inputs this is the
    numerator of compact spread on the squared axis points. -/
def projectionSquare (x z : F) : F := (x†*z+x*z†)*(x†*z+x*z†)

theorem projection_expand (ux : x*x† = 𝟙) (uz : z*z† = 𝟙) :
    projectionSquare x z = two + (x*x)†*(z*z) + (x*x)*(z*z)† := by
  calc
    _ = two*(x*x†)*(z*z†) + (x*x)†*(z*z) + (x*x)*(z*z)† := by
      xring [projectionSquare,two]
    _ = _ := by rw [ux,uz,mul1,mul1]

theorem projection_axis (ux : x*x† = 𝟙) (uz : z*z† = 𝟙) :
    projectionSquare x z = (𝟙 + (x*x)*(z*z)†)*(𝟙 + (x*x)*(z*z)†)† := by
  rw [projection_expand ux uz]
  calc
    _ = 𝟙 + (x*x)†*(z*z) + (x*x)*(z*z)† + ((x*x†)*(z*z†))*((x*x†)*(z*z†)) := by
      rw [ux,uz]
      xring [two]
    _ = _ := by xring

theorem projection_diag (ux : x*x† = 𝟙) : projectionSquare x x = four := by
  unfold projectionSquare
  rw [mulC x†,ux]
  xring [two,four]

theorem projection_mass (p : Sampled S L) (h : Angular L)
    (u : ∀ z, S z → z*z† = 𝟙) (sx : S x) :
    L (fun z => projectionSquare x z) = two*four := by
  obtain ⟨con,_,m,_⟩ := moments p h
  have s := star p (fun z => z*z)
  rw [m,cj0] at s
  refine (agree p _ _ (fun z sz => projection_expand (u x sx) (u z sz))).trans ?_
  rw [plus p,plus p,scale p,scale p,m,s,con,mul_zero,mul_zero,add0,add0]

/-- The error of one diagonal composition only sees fourth powers. -/
theorem projection_error (ux : x*x† = 𝟙) (uz : z*z† = 𝟙) :
    projectionSquare x z * projectionSquare z x + two =
      four * projectionSquare x z +
      (((x*x)*(x*x))† * ((z*z)*(z*z)) + ((x*x)*(x*x)) * ((z*z)*(z*z))†) := by
  have sym : projectionSquare z x = projectionSquare x z := by xring [projectionSquare]
  rw [sym,projection_expand ux uz]
  have t : (x*x)†*(z*z) * ((x*x)*(z*z)†) = 𝟙 := by
    calc
      _ = ((x*x†)*(z*z†))*((x*x†)*(z*z†)) := by xring
      _ = _ := by rw [ux,uz,mul1,mul1]
  calc
    _ = four * (two + (x*x)†*(z*z) + (x*x)*(z*z)†) +
        (((x*x)*(x*x))† * ((z*z)*(z*z)) + ((x*x)*(x*x)) * ((z*z)*(z*z))†)
        + two * ((x*x)†*(z*z) * ((x*x)*(z*z)†) + -𝟙) := by xring [two,four]
    _ = _ := by rw [t,addN,mul_zero,add0]

/-- Only the old diagonal is required to survive composition with the
    same row mass. Fixed weights may be signed. -/
theorem projection_fourth (p : Sampled S L) (h : Angular L)
    (u : ∀ z, S z → z*z† = 𝟙)
    (diag : ∀ x, S x →
      L (fun z => projectionSquare x z * projectionSquare z x) =
        projectionSquare x x * L (fun z => projectionSquare x z)) :
    ∀ x, S x → ∀ y, S y → (y*y)*(y*y) = (x*x)*(x*x) := by
  let f := fun t : F => (t*t)*(t*t)
  let m := L f
  have con := (moments p h).1
  have e (x : F) (sx : S x) : (f x)†*m + f x*m† = two*four := by
    have q := agree p (fun z => projectionSquare x z * projectionSquare z x + two)
      (fun z => four * projectionSquare x z + ((f x)† * f z + f x * (f z)†))
      (fun z sz => projection_error (u x sx) (u z sz))
    rw [plus p,plus p,plus p,con,scale p,scale p,scale p,star p,
      diag x sx,projection_diag (u x sx)] at q
    exact add_cancel q.symm
  have norm : m*m† = four*four := by
    have q := agree p (fun x => m*(f x)† + m†*f x) (fun _ => two*four) (fun x sx => by
      dsimp only
      rw [mulC m,mulC m†]
      exact e x sx)
    rw [plus p,scale p,scale p,star p,con] at q
    apply mul_cancel two_ne
    calc
      _ = m*(L f)† + m†*L f := by change two*(m*m†) = m*m† + m†*m; xring [two]
      _ = _ := by rw [q,mulA]
  have constant (x : F) (sx : S x) : m = four*f x := by
    have ux : f x*(f x)† = 𝟙 := by
      calc
        _ = ((x*x†)*(x*x†))*((x*x†)*(x*x†)) := by dsimp only [f]; xring
        _ = _ := by rw [u x sx,mul1,mul1]
    have sq : (m + -(four*f x))*(m + -(four*f x)) = 𝟘 := by
      calc
        _ = (m*f x)*((f x)†*m + f x*m†) + -(m*m†*(f x*f x)) +
             m*m*(𝟙 + -(f x*(f x)†)) + -(two*four*m*f x) + four*four*(f x*f x) := by
          xring [two]
        _ = _ := by rw [e x sx,norm,ux]; xring
    rcases Fld.dec (m + -(four*f x)) 𝟘 with eq|ne
    · exact neg_inj (neg_unique eq).symm
    exact (mul_ne ne ne sq).elim
  exact fun x sx y sy => mul_cancel (mul_ne two_ne two_ne)
    ((constant y sy).symm.trans (constant x sx))

theorem projection_collapse (ux : x*x† = 𝟙) (uz : z*z† = 𝟙)
    (eq : (z*z)*(z*z) = (x*x)*(x*x)) :
    projectionSquare x z = two + two*((x*x)†*(z*z)) := by
  have e : (x*x)*(z*z)† = (x*x)†*(z*z) := by
    calc
      _ = (x*x)*(x*x)*((x*x)†*(z*z)†) := by
        refine Eq.trans (b:=(x*x†)*(x*x†)*((x*x)*(z*z)†)) ?_ ?_
        · rw [ux,mul1,one_mul]
        xring
      _ = (z*z†)*(z*z†)*((x*x)†*(z*z)) := by rw [←eq]; xring
      _ = _ := by rw [uz,mul1,one_mul]
  rw [projection_expand ux uz,e]
  xring [two]

/-- Reproduction holds at every pair once the fourth powers agree.
    Its coefficient is the actual row mass. -/
theorem projection_reproduce (p : Sampled S L) (h : Angular L)
    (u : ∀ z, S z → z*z† = 𝟙)
    (common : ∀ x, S x → ∀ y, S y → (y*y)*(y*y) = (x*x)*(x*x)) :
    ∀ x, S x → ∀ y, S y →
      L (fun z => projectionSquare x z * projectionSquare z y) =
        projectionSquare x y * L (fun z => projectionSquare x z) := by
  intro x sx y sy
  obtain ⟨con,_,m,_⟩ := moments p h
  have s := star p (fun z => z*z)
  rw [m,cj0] at s
  refine (agree p _ (fun z => two*projectionSquare x y +
      (four*(x*x)†)*(z*z) + (four*(y*y))*(z*z)†) ?_).trans ?_
  · intro z sz
    dsimp only
    rw [projection_collapse (u x sx) (u z sz) (common x sx z sz),
      projection_collapse (u z sz) (u y sy) (common z sz y sy),
      projection_collapse (u x sx) (u y sy) (common x sx y sy)]
    calc
      _ = two*(two + two*((x*x)†*(y*y))*((z*z†)*(z*z†))) +
          (four*(x*x)†)*(z*z) + (four*(y*y))*(z*z)† := by xring [four,two]
      _ = _ := by rw [u z sz,mul1,mul1]
  rw [plus p,plus p,con,scale p,scale p,m,s,projection_mass p h u sx]
  xring

theorem projection_iff (p : Sampled S L) (h : Angular L)
    (u : ∀ z, S z → z*z† = 𝟙) :
    (∀ x, S x →
      L (fun z => projectionSquare x z * projectionSquare z x) =
        projectionSquare x x * L (fun z => projectionSquare x z)) ↔
    (∀ x, S x → ∀ y, S y → (y*y)*(y*y) = (x*x)*(x*x)) :=
  ⟨projection_fourth p h u,fun c x sx => projection_reproduce p h u c x sx x sx⟩

theorem projection_return_iff (p : Sampled S L) (h : Angular L)
    (u : ∀ z, S z → z*z† = 𝟙) :
    (∀ x, S x →
      L (fun z => projectionSquare x z * projectionSquare z x) =
        projectionSquare x x * L (fun z => projectionSquare x z)) ↔
    (∀ x, S x → ∀ y, S y →
      L (fun z => projectionSquare x z * projectionSquare z y) =
        projectionSquare x y * L (fun z => projectionSquare x z)) :=
  ⟨fun d => projection_reproduce p h u (projection_fourth p h u d),
   fun q x sx => q x sx x sx⟩

#print axioms projectionSquare
#print axioms projection_expand
#print axioms projection_axis
#print axioms projection_diag
#print axioms projection_mass
#print axioms projection_error
#print axioms projection_fourth
#print axioms projection_collapse
#print axioms projection_reproduce
#print axioms projection_iff
#print axioms projection_return_iff
end Concise.FieldModel.AngularRead
