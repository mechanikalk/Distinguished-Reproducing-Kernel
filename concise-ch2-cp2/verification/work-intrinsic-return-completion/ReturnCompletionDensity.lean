import ReturnCompletionDecided


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}


variable {L : X → X → X → Prop}
variable {s n g : X}


variable {A B : X → X → X → X → Prop} {r q : X}

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}

/-- If a nonempty bounded set is closed under translation by a positive
    scalar, translating its supremum back yields a smaller upper bound. -/
theorem lub_shift_impossible (s : Start Q e f o) (c : lub_decided Q e f o)
    (sr : SquareValue Q e f r) (nr : ¬ Origin Q r)
    (inside : ∀ x, U x → cb_constructible Q e f o x)
    (dec : ∀ x, cb_constructible Q e f o x → U x ∨ ¬ U x)
    (pop : ∃ x, U x)
    (bound : ∃ b, lub_upper Q e f U b)
    (step : ∀ x, U x → ∃ y, U y ∧ Plus Q e f x r y) : False := by
  have p := s.1.spine
  have g := Seed.moves p.incidence p.moves
  obtain ⟨a,upper,least⟩ := c U inside dec pop bound
  have ar := norm_square_fixed p sr
  obtain ⟨b,rb⟩ := g.solve p.origin ar.1 upper.1.1
  have br := g.commute p.origin rb
  have less : NormLess Q e b a :=
    lub_lt s ⟨r,sr,br⟩ ((norm_strict p br).mpr nr)
  refine lub_absurd s less (least b ⟨norm_fixed_gap p ar upper.1 rb,?_⟩)
  intro x hx
  obtain ⟨y,hy,xr⟩ := step x hx
  exact (norm_add_iff p (g.commute p.origin xr) rb).mp (upper.2 y hy)

/-- No fixed scalar bounds the generated line. Closure under adding the
    unit is enough to contradict the least-upper-bound property. -/
theorem lub_cofinal (h : rf_law Q e o) (s : Start Q e f o) (c : lub_decided Q e f o)
    (ax : Adjoint Q e f x x) :
    (∀ z, cb_constructible Q e f o z → NormLess Q e x z → False) → False := by
  intro no
  have p := s.1.spine
  have se : SquareValue Q e f e := ⟨e,e,adjoint_unit p,p.unit_right (.inl rfl)⟩
  refine lub_shift_impossible s c se p.unit (U:=cb_constructible Q e f o)
    (fun _ cz => cz) (fun _ cz => .inl cz) ⟨e,cb_one⟩ ⟨x,ax,?_⟩ ?_
  · intro z cz
    exact (lub_cases h s ax (cb_real s cz)).resolve_left (no z cz)
  intro z cz
  obtain ⟨w,zw⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin
    (cb_real s cz).1 (show Radial Q e e from .inl rfl)
  exact ⟨w,cb_add cz cb_one zw,zw⟩

/-- Negation gives a generated lower bound in the same negative form,
    without choosing a global sequence of rational approximations. -/
theorem lub_coinitial (h : rf_law Q e o) (s : Start Q e f o) (c : lub_decided Q e f o)
    (ax : Adjoint Q e f x x) :
    (∀ z, cb_constructible Q e f o z → NormBelow Q e f z x → False) → False := by
  intro no
  have p := s.1.spine
  have g := Seed.moves p.incidence p.moves
  obtain ⟨a,aa,xa⟩ := cx_mirror p ax
  apply lub_cofinal h s c aa
  intro z cz az
  have fz := cb_real s cz
  obtain ⟨b,_,zb⟩ := cx_mirror p fz
  obtain ⟨u,xz⟩ := g.sum_exists p.origin ax.1 fz.1
  have ou := (norm_add_iff p xa xz).mpr (lub_le s az)
  exact no b (cb_neg cz zb) ((norm_add_iff p zb (g.commute p.origin xz)).mp ou)

/-- Apply cofinality to 1/d and take a reciprocal. Positive generated
    steps therefore occur below every positive d, even if d is outside
    the generated line. -/
theorem lub_small_step (h : rf_law Q e o) (s : Start Q e f o) (c : lub_decided Q e f o)
    (sd : SquareValue Q e f d) (nd : ¬ Origin Q d) :
    (∀ r, cb_constructible Q e f o r → SquareValue Q e f r →
      ¬ Origin Q r → NormLess Q e r d → False) → False := by
  intro no
  have p := s.1.spine
  have g := Seed.moves p.incidence p.moves
  have nc : NormsCentral Q e f := unit_central (cx_ab s)
  have ad := norm_square_fixed p sd
  obtain ⟨u,ru,_,du,_,_⟩ := p.two_sided_inverse ad.1 nd
  have su := square_inverse p nc sd du
  apply lub_cofinal h s c (norm_square_fixed p su)
  intro z cz uz
  obtain ⟨_,st,add⟩ := lub_le s uz
  have sz := square_sum p s.from_contact su st add
  have nz : ¬ Origin Q z := by
    intro zero
    obtain rfl := p.pin zero
    exact lub_absurd s uz ⟨u,su,g.commute p.origin (g.plus_zero ru p.origin)⟩
  have rz := (cb_real s cz).1
  obtain ⟨r,_,nr,zr,_,_⟩ := p.two_sided_inverse rz nz
  have sr := square_inverse p nc sz zr
  apply no r (cb_inv cz zr) sr nr
  rcases lub_cases h s (norm_square_fixed p sr) ad with rd|dr
  · exact rd
  obtain ⟨v,zd⟩ := p.product rz ad.1
  have ve := norm_mul p nc sz zd zr dr
  exact (lub_absurd s uz ((norm_mul_iff p nc sd nd (cx_ab s zd) du).mp ve)).elim

/-- For z ≤ x and a step r below the gap y − x, one has z + r < y. -/
theorem lub_step_below (s : Start Q e f o) (ax : Adjoint Q e f x x)
    (gap : Plus Q e f x d y) (zx : NormBelow Q e f z x)
    (ar : Adjoint Q e f r r) (rd : NormLess Q e r d)
    (step : Plus Q e f z r w) : NormLess Q e w y := by
  have p := s.1.spine
  have g := Seed.moves p.incidence p.moves
  obtain ⟨v,xr⟩ := g.sum_exists p.origin ax.1 ar.1
  have wv := (norm_add_iff p (g.commute p.origin step) (g.commute p.origin xr)).mpr zx
  have vy := (norm_add_iff p xr gap).mpr (lub_le s rd)
  refine lub_lt s (norm_trans p s.from_contact wv vy) ?_
  intro eq
  have same := norm_antisymm p vy (eq ▸ wv : NormBelow Q e f y v)
  exact rd.2 (g.cancel p.origin (same ▸ xr : Plus Q e f x r y) gap)

/-- A gap free of generated points makes the generated scalars ≤ x
    stable under a small positive generated step. This contradicts
    boundedness via the least upper bound of that set. -/
theorem lub_decided_dense (h : rf_law Q e o) (s : Start Q e f o) (c : lub_decided Q e f o) :
    lub_dense Q e f o := by
  intro x y ax _ xy no
  have p := s.1.spine
  obtain ⟨d,sd,gap⟩ := lub_le s xy
  apply lub_small_step h s c sd ((norm_strict p gap).mp xy.2)
  intro r cr sr nr rd
  apply lub_coinitial h s c ax
  intro u cu ux
  let U := fun z => cb_constructible Q e f o z ∧ NormBelow Q e f z x
  refine lub_shift_impossible s c sr nr (U:=U) (fun _ i => i.1) ?_
    ⟨u,cu,ux⟩ ⟨x,ax,fun _ i => i.2⟩ ?_
  · intro z cz
    rcases lub_decide_le h s (cb_real s cz) ax with zx|nz
    · exact .inl ⟨cz,zx⟩
    exact .inr (fun i => nz i.2)
  rintro z ⟨cz,zx⟩
  have ar := cb_real s cr
  obtain ⟨w,step⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin (cb_real s cz).1 ar.1
  have cw := cb_add cz cr step
  have wy := lub_step_below s ax gap zx ar rd step
  exact ⟨w,⟨cw,(lub_cases h s ax (cb_real s cw)).resolve_left (fun xw => no w cw xw wy)⟩,step⟩

theorem lub_density (h : rf_law Q e o) (s : Start Q e f o) (c : lub_complete Q e f) :
    lub_dense Q e f o := lub_decided_dense h s (lub_decided_of s c)

#print axioms lub_shift_impossible
#print axioms lub_cofinal
#print axioms lub_coinitial
#print axioms lub_small_step
#print axioms lub_step_below
#print axioms lub_decided_dense
#print axioms lub_density
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
