import NativeCodeSolution

/-! The cubic at the first unit separates the two candidate markings.
Writing j for the opposite of i, one has i(1+j)=1+i and i³=j.
A common cube would be fixed by multiplication by j. It is nonzero,
so cancellation would force j to be the unit. -/
set_option genInjectivity false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Plus Times Opposite Power)
open PencilMoves (product_axis cancel_factor)
variable {X : Type} {Q : X → X → Prop} {e f i j x y z : X}

private theorem cube_steps (h : Three Q e f i) (pow : Power Q e f x 3 z) :
    ∃ w, Times Q e f x x w ∧ Times Q e f w x z := by
  obtain ⟨_,p,r,t,_⟩ := h.ground
  obtain ⟨_,⟨_,⟨_,⟨rx,rfl⟩,start⟩,square⟩,last⟩ := pow
  exact ⟨_,(p.full_rays r t).single start (p.one_times rx) ▸ square,last⟩

private theorem cube_at_unit (h : Three Q e f i) (rx : Radial Q e x) (v : Compact Q e f x e z) :
    ∃ y, Plus Q e f e x y ∧ Power Q e f y 3 z := by
  obtain ⟨_,p,r,t,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,y,pair,rest⟩ := v
  change Plus Q e f e _ y ∧ Power Q e f y 3 z at rest
  exact ⟨y,p.pairing_unique r t pair (pair_first h (p.on_axis rx ho)) ▸ rest⟩

theorem cubic_disjoint (h : Three Q e f i) (opp : Opposite Q e f i j)
    (left : Compact Q e f i e z) (right : Compact Q e f j e z) : False := by
  obtain ⟨_,p,r,t,_⟩ := h.ground
  obtain ⟨o,ho,add⟩ := id opp
  obtain ⟨_,star,⟨_,hw,other⟩,ij⟩ := h.imag_unit
  obtain rfl := p.cancel ho (p.zero_unique hw ho ▸ other) add
  have rays := p.full_rays r t
  have ne := h.opposite_distinct opp
  have ni : i≠e := by
    intro eq
    have je := rays.single (p.one_times star.2.1) (eq ▸ ij)
    exact ne (eq.trans je.symm)
  obtain ⟨x,ax,px⟩ := cube_at_unit h star.1 left
  obtain ⟨y,ay,py⟩ := cube_at_unit h star.2.1 right
  have nz : ¬ Origin Q z := by
    intro hz
    have hy := (cube_zero h py).mp hz
    exact ni (p.cancel ho (p.commute ho add) (p.commute ho (p.zero_unique hy ho ▸ ay)))
  obtain ⟨_,mul⟩ := p.product_exists r t star.1 ay.1
  have plus := p.left_dist r t h.no_box ay (p.times_one r star.1) ij mul
  have iy : Times Q e f i y x := p.single ho plus (p.commute ho ax) ▸ mul
  obtain ⟨_,neg,ii⟩ := h.square
  obtain ⟨_,mi⟩ := p.product_exists r t (product_axis ii) star.1
  obtain ⟨_,hu,neg'⟩ := p.neg_one_mul r t h.no_box neg mi
  obtain rfl := p.cancel ho (p.zero_unique hu ho ▸ neg') add
  obtain ⟨_,xx,x3⟩ := cube_steps h px
  obtain ⟨_,yy,y3⟩ := cube_steps h py
  have square := h.clear_product iy iy yy ii xx
  have cube := h.clear_product square iy y3 mi x3
  have je := cancel_factor rays nz (h.drawing_comm cube) (p.times_one r (product_axis y3))
  exact ni (rays.single (p.times_one r star.1) (je ▸ ij))

theorem cubic_distinguishes (h : Three Q e f i) (opp : Opposite Q e f i j) :
    ∃ z, Compact Q e f i e z ∧ ¬ Compact Q e f j e z := by
  obtain ⟨z,_,left,_⟩ := compact_value h i e
  exact ⟨z,left,cubic_disjoint h opp left⟩

theorem cubic_marks (h : Three Q e f i) (k : Three Q e f j)
    (left : Compact Q e f i e z) (right : Compact Q e f j e z) : i=j := by
  obtain ⟨_,_,_,opp,_,_,_,marks⟩ := h.orientations
  rcases (marks j).mp k with eq|eq
  · exact eq.symm
  · exact False.elim (cubic_disjoint h opp left (eq ▸ right))

theorem cubic_excludes (h : Three Q e f i) (opp : Opposite Q e f i j)
    (g : X → X) (unit : g e=e) (move : g i=j) :
    ¬ (∀ x y z, Compact Q e f x y z ↔ Compact Q e f (g x) (g y) z) := by
  intro same
  obtain ⟨z,left,no⟩ := cubic_distinguishes h opp
  have right := (same i e z).mp left
  rw [unit,move] at right
  exact no right

#print axioms cubic_disjoint
#print axioms cubic_distinguishes
#print axioms cubic_marks
#print axioms cubic_excludes
end Concise.NativeIncidenceDiagram.LocalBook.Profile
