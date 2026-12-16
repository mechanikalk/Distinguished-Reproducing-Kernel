import NativeCodeForm
import NativeCodeDecide
import NativeCodeComputeSearch
import NativeCodePlane

/-! Compute a code by the first successful integer cross-product tests.
Point witnesses establish that search terminates. The resulting codes
are literally the same in any two marked diagrams satisfying Three. -/
set_option genInjectivity false
set_option maxHeartbeats 3500000
set_option maxRecDepth 15000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Plus Times Conjugate Inverse)
variable {X Y : Type} {Q : X → X → Prop} {R : Y → Y → Prop}
variable {e f i x y u : X} {a b c : Y} {z w : GaussianCode} {A : Form}

def decide_part (h : Three Q e f i) (s t : Part) : Decidable (s.Equal t Q e f) :=
  decide_equal h (.mul t.bot s.top) (.mul s.bot t.top)

def decide_form (h : Three Q e f i) (s t : Form) : Decidable (s.Equal t Q e f) :=
  match decide_part h s.re t.re with
  | .isFalse bad => .isFalse (fun g => bad g.1)
  | .isTrue re =>
    match decide_part h s.im t.im with
    | .isFalse bad => .isFalse (fun g => bad g.2)
    | .isTrue im => .isTrue ⟨re,im⟩

def find_form (h : Three Q e f i) (A : Form) (existsAt : ∃ x, A.At Q e f i x) :
    GaussianCode :=
  (search_code (fun z => A.Equal (.ofCode z) Q e f)
    (fun z => decide_form h A (.ofCode z))
    (by obtain ⟨_,atPoint⟩ := existsAt; exact Form.normalize h atPoint)).val

theorem compute_form (h : Three Q e f i) (g : A.At Q e f i x)
    (existsAt : ∃ v, A.At Q e f i v) :
    PointEncoded Q e f i (find_form h A existsAt) x := by
  let z := search_code (fun z => A.Equal (.ofCode z) Q e f)
    (fun z => decide_form h A (.ofCode z)) (Form.normalize h g)
  obtain ⟨_,enc⟩ := encode h z.val
  have eq := (Form.test h g ((Form.at_code h).mpr enc)).mpr z.property
  exact eq.symm ▸ enc

theorem find_form_agree (h : Three Q e f i) (k : Three R a b c) (A : Form)
    (g : ∃ x, A.At Q e f i x) (l : ∃ p, A.At R a b c p) :
    find_form h A g = find_form k A l :=
  search_code_agree _ _ (fun z => Form.transfer h k A (.ofCode z)) _ _

private theorem realized (h : Three Q e f i) (z : GaussianCode) :
    ∃ x, (Form.ofCode z).At Q e f i x := by
  obtain ⟨_,enc⟩ := encode h z
  exact ⟨_,(Form.at_code h).mpr enc⟩

def cadd (h : Three Q e f i) (z w : GaussianCode) : GaussianCode :=
  find_form h ((Form.ofCode z).sum (.ofCode w)) (by
    obtain ⟨_,m,r,_,_⟩ := h.ground
    obtain ⟨_,ho⟩ := r.origin
    obtain ⟨_,g⟩ := realized h z
    obtain ⟨_,l⟩ := realized h w
    obtain ⟨_,add⟩ := m.sum_exists ho g.axis l.axis
    exact ⟨_,g.add h l add⟩)

def cmul (h : Three Q e f i) (z w : GaussianCode) : GaussianCode :=
  find_form h ((Form.ofCode z).product (.ofCode w)) (by
    obtain ⟨_,m,r,t,_⟩ := h.ground
    obtain ⟨_,g⟩ := realized h z
    obtain ⟨_,l⟩ := realized h w
    obtain ⟨_,prod⟩ := m.product_exists r t g.axis l.axis
    exact ⟨_,g.mul h l prod⟩)

def cstar (h : Three Q e f i) (z : GaussianCode) : GaussianCode :=
  find_form h ⟨(Form.ofCode z).re,(Form.ofCode z).im.opposite⟩ (by
    obtain ⟨_,m,r,_,_⟩ := h.ground
    obtain ⟨_,g⟩ := realized h z
    obtain ⟨_,star⟩ := m.conjugate_exists r g.axis
    exact ⟨_,g.star h star⟩)

theorem compute_add (h : Three Q e f i) (hx : PointEncoded Q e f i z x)
    (hy : PointEncoded Q e f i w y) (plus : Plus Q e f x y u) :
    PointEncoded Q e f i (cadd h z w) u :=
  compute_form h (((Form.at_code h).mpr hx).add h ((Form.at_code h).mpr hy) plus) _

theorem compute_mul (h : Three Q e f i) (hx : PointEncoded Q e f i z x)
    (hy : PointEncoded Q e f i w y) (prod : Times Q e f x y u) :
    PointEncoded Q e f i (cmul h z w) u :=
  compute_form h (((Form.at_code h).mpr hx).mul h ((Form.at_code h).mpr hy) prod) _

theorem compute_star (h : Three Q e f i) (hx : PointEncoded Q e f i z x)
    (conj : Conjugate Q e f x u) : PointEncoded Q e f i (cstar h z) u :=
  compute_form h (((Form.at_code h).mpr hx).star h conj) _

theorem cadd_agree (h : Three Q e f i) (k : Three R a b c) (z w : GaussianCode) :
    cadd h z w = cadd k z w := find_form_agree h k _ _ _

theorem cmul_agree (h : Three Q e f i) (k : Three R a b c) (z w : GaussianCode) :
    cmul h z w = cmul k z w := find_form_agree h k _ _ _

theorem cstar_agree (h : Three Q e f i) (k : Three R a b c) (z : GaussianCode) :
    cstar h z = cstar k z := find_form_agree h k _ _ _

private theorem nonzero_at (h : Three Q e f i) (g : (Form.ofCode z).At Q e f i x)
    (nz : ¬ (Form.ofCode z).Equal .nil Q e f) : ¬ Origin Q x :=
  fun ho => nz ((Form.test h g (Form.zero h ho)).mp rfl)

private theorem inverse_hit (h : Three Q e f i) (z : GaussianCode)
    (nz : ¬ (Form.ofCode z).Equal .nil Q e f) :
    ∃ w, ((Form.ofCode z).product (.ofCode w)).Equal .unit Q e f := by
  obtain ⟨_,m,r,t,_⟩ := h.ground
  obtain ⟨x,g⟩ := realized h z
  obtain ⟨y,_,_,inv,_⟩ := m.right_inverse r t g.axis (nonzero_at h g nz)
  obtain ⟨A,draw⟩ := h.drawn_iff_gaussian.mpr g.finite
  obtain ⟨w,enc⟩ := complete_code h (x:=y) ⟨.inv A,x,draw,inv⟩
  exact ⟨w,(Form.test h (g.mul h ((Form.at_code h).mpr enc) inv) (Form.one h)).mp rfl⟩

/-- The total code operation returns the zero code at a pole.
The point inverse law below is asserted only for actual inverse drawings. -/
def cinv (h : Three Q e f i) (z : GaussianCode) : GaussianCode :=
  match decide_form h (.ofCode z) .nil with
  | .isTrue _ => ⟨0,0,0⟩
  | .isFalse nz =>
    (search_code (fun w => ((Form.ofCode z).product (.ofCode w)).Equal .unit Q e f)
      (fun w => decide_form h ((Form.ofCode z).product (.ofCode w)) .unit)
      (inverse_hit h z nz)).val

theorem cinv_zero (h : Three Q e f i) (hx : PointEncoded Q e f i z x)
    (ho : Origin Q x) : cinv h z = ⟨0,0,0⟩ := by
  unfold cinv
  split
  · rfl
  · rename_i nz _
    exact False.elim (nonzero_at h ((Form.at_code h).mpr hx) nz ho)

theorem compute_inv (h : Three Q e f i) (hx : PointEncoded Q e f i z x)
    (inv : Inverse Q e f x u) : PointEncoded Q e f i (cinv h z) u := by
  obtain ⟨_,m,r,t,_⟩ := h.ground
  have g := (Form.at_code h).mpr hx
  have nx := (m.factors_nonzero r t inv (m.unit_from_reflection r)).1
  unfold cinv
  split
  · rename_i zero _
    obtain ⟨_,ho⟩ := r.origin
    exact False.elim (nx (((Form.test h g (Form.zero h ho)).mpr zero).symm ▸ ho))
  · rename_i nz _
    let found := search_code (fun w => ((Form.ofCode z).product (.ofCode w)).Equal .unit Q e f)
      (fun w => decide_form h ((Form.ofCode z).product (.ofCode w)) .unit)
      (inverse_hit h z nz)
    obtain ⟨y,enc⟩ := encode h found.val
    have l := (Form.at_code h).mpr enc
    obtain ⟨_,prod⟩ := m.product_exists r t g.axis l.axis
    have eq := (Form.test h (g.mul h l prod) (Form.one h)).mpr found.property
    have other : Inverse Q e f x y := eq ▸ prod
    exact PencilMoves.cancel_factor (m.full_rays r t) nx other inv ▸ enc

theorem cinv_agree (h : Three Q e f i) (k : Three R a b c) (z : GaussianCode) :
    cinv h z = cinv k z := by
  have zero := Form.transfer h k (Form.ofCode z) .nil
  unfold cinv
  split <;> split
  · rfl
  · rename_i no _
    exact False.elim (no (zero.mp (by assumption)))
  · rename_i yes _
    exact False.elim (show False from (by apply (show ¬ (Form.ofCode z).Equal .nil Q e f from by assumption); exact zero.mpr yes))
  · apply search_code_agree
    exact fun _ => Form.transfer h k _ _

#print axioms decide_part
#print axioms decide_form
#print axioms find_form
#print axioms compute_form
#print axioms find_form_agree
#print axioms cadd
#print axioms cmul
#print axioms cstar
#print axioms cinv
#print axioms compute_add
#print axioms compute_mul
#print axioms compute_star
#print axioms compute_inv
#print axioms cinv_zero
#print axioms cadd_agree
#print axioms cmul_agree
#print axioms cstar_agree
#print axioms cinv_agree
end Concise.NativeIncidenceDiagram.LocalBook.Profile
