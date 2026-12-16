import ModSpinScalar

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.FieldModel.Modulus
open ClaudeModel ClaudeModel.Fld ClaudeModel.CycleForms PhaseGrowth
variable {F X : Type} [Fld F]

open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Probes (Entries)

/-- A surjective symmetry of the table that fixes every output label. -/
def Directed (K : X → X → X) (g : X → X) : Prop :=
  (∀ z, ∃ w, g w = z) ∧ ∀ x y, K (g x) (g y) = K x y ∧ g (K x y) = K x y

/-- A global reversal transports each output to the opposite cell. -/
def Reversing (K : X → X → X) (g : X → X) : Prop :=
  (∀ z, ∃ w, g w = z) ∧ ∀ x y, K (g x) (g y) = K y x ∧ g (K x y) = K y x

def spin (b : F) (x : Pt F) : Pt F := (x.1,b*x.2)

def reflect (b : F) (x : Pt F) : Pt F := (x.1†,b*x.2†)

/-- Native probe transport recovers the Hermitian product before
    any linear representation of the symmetry has been chosen. -/
theorem spin_gram {g : Pt F → Pt F} (d : Directed compactPoint g) (x y : Pt F) :
    h (g x) (g y) = h x y := by
  let K := Entries (compactPoint (F:=F))
  let D := fun a b => g a = b
  have t : Transport K D := by
    refine ⟨fun a => ⟨g a,rfl⟩,d.1,?_⟩
    intro a b c e ga gb w
    change g a = c at ga
    change g b = e at gb
    change compactPoint a b = w ↔ compactPoint c e = w
    rw [← ga,← gb,(d.2 a b).1]
  obtain ⟨law,eq⟩ := ReflectionExamples.model_frame F
  have p := (model_tests F).1.geometry.spine
  have pair (a b : Pt F) : Projective.pairing (Links K) pe a b (h a b,𝟘) :=
    (eq.pairing _ _ _ _).mp (pair_grid p (model_grid a.1 a.2) (model_grid b.1 b.2)
      (model_adjoint _) (model_adjoint _) (model_times _ _) (model_times _ _) (model_plus _ _))
  have same := ((law.source.transport_probes D).mp t).2.2
    (show D x (g x) from rfl) (show D y (g y) from rfl)
  exact congrArg Prod.fst ((probe_equal law.spine (pair x y) (pair (g x) (g y))).mp same).symm

theorem spin_directed {b : F} (unit : b*b† = 𝟙) : Directed compactPoint (spin b) := by
  have q (x y : Pt F) : h (spin b x) (spin b y) = h x y := by
    calc
      _ = x.1*y.1† + (b*b†)*(x.2*y.2†) := by fring [spin,h]
      _ = _ := by rw [unit,one_mul]; rfl
  refine ⟨fun z => ⟨spin b† z,pair_eq rfl ?_⟩,fun x y =>
    ⟨(ray_tables (q x y)).1,pair_eq rfl (mul_zero b)⟩⟩
  change b*(b†*z.2) = z.2
  rw [← mulA,unit,one_mul]

theorem directed_form {g : Pt F → Pt F} (d : Directed compactPoint g) :
    ∃ b : F, b*b† = 𝟙 ∧ ∀ x, g x = spin b x := by
  have e : g pe = pe := by
    have t := (d.2 po po).2
    rw [PhaseGrowth.constant_row] at t
    exact t
  have first (x : Pt F) : (g x).1 = x.1 := by
    have t := spin_gram d x pe
    rw [e,h_pe,h_pe] at t
    exact t
  let b := (g pf).2
  have f : g pf = (𝟘,b) := pair_eq (first pf) rfl
  have unit : b*b† = 𝟙 := by
    have t := spin_gram d pf pf
    rw [f,h_pf] at t
    exact (by fring [h] : b*b† = h (𝟘,b) (𝟘,b)).trans t
  refine ⟨b,unit,fun x => pair_eq (first x) ?_⟩
  have t := spin_gram d x pf
  rw [f,h_pf] at t
  calc
    (g x).2 = (b*b†)*(g x).2 := by rw [unit,one_mul]
    _ = b*h (g x) (𝟘,b) := by fring [h]
    _ = b*x.2 := by rw [t]

theorem spin_reversing {b : F} (unit : b*b† = 𝟙) : Reversing compactPoint (reflect b) := by
  have q (x y : Pt F) : h (reflect b x) (reflect b y) = h y x := by
    calc
      _ = y.1*x.1† + (b*b†)*(y.2*x.2†) := by fring [reflect,h]
      _ = _ := by rw [unit,one_mul]; rfl
  refine ⟨fun z => ⟨reflect b z,pair_eq (cjJ _) ?_⟩,fun x y =>
    ⟨(ray_tables (q x y)).1,pair_eq ?_ (by change b*𝟘† = 𝟘; rw [cj0,mul_zero])⟩⟩
  · change b*(b*z.2†)† = z.2
    rw [cjM,cjJ,← mulA,unit,one_mul]
  change (cu (𝟙+h x y))† = cu (𝟙+h y x)
  rw [cu,cu,cjM,cjM,cjA,cj1,swap]

theorem reversing_form {g : Pt F → Pt F} (d : Reversing compactPoint g) :
    ∃ b : F, b*b† = 𝟙 ∧ ∀ x, g x = reflect b x := by
  let j := reflect (𝟙:F)
  have rev : Reversing compactPoint j := spin_reversing (by rw [cj1,mul1])
  have square (x : Pt F) : j (j x) = x := by
    refine pair_eq (cjJ _) ?_
    change 𝟙*(𝟙*x.2†)† = x.2
    rw [one_mul,one_mul,cjJ]
  have dir : Directed compactPoint (fun x => g (j x)) := by
    constructor
    · intro z
      obtain ⟨w,hw⟩ := d.1 z
      exact ⟨j w,(congrArg g (square w)).trans hw⟩
    intro x y
    exact ⟨(d.2 (j x) (j y)).1.trans (rev.2 y x).1,
      (congrArg g (rev.2 x y).2).trans (d.2 y x).2⟩
  obtain ⟨b,unit,k⟩ := directed_form dir
  refine ⟨b,unit,fun x => ?_⟩
  have p := k (j x)
  rw [square] at p
  exact p.trans (pair_eq rfl (congrArg (fun t => b*t) (one_mul _)))

#print axioms Directed
#print axioms Reversing
#print axioms spin
#print axioms reflect
#print axioms spin_gram
#print axioms spin_directed
#print axioms directed_form
#print axioms spin_reversing
#print axioms reversing_form
end Concise.FieldModel.Modulus
