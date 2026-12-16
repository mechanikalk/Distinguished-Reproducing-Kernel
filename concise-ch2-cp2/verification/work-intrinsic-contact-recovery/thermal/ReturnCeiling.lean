import thermal.ReturnFinite
/-! Repeated diagonal comparisons exceed any prescribed generated mark.
    Neither finiteness of a stage nor a choice of a chain is needed. -/

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Growth
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Plus Times)
open PencilMoves (product_axis zero_axis)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)

variable {X : Type} {Q : X → X → Prop} {K L : X → X → X → Prop}
variable {e f o x y z a b c d r s t u v m w : X}

variable {S : X → Prop} {A : Nat → X → Prop} {N : X}

/-- A uniform bound on the number of steps depends on the mark alone.
    The update need only admit the returned diagonal values. -/
theorem crosses (law : Repeat.Law K e f o) (mark : Mark (Links K) e N) :
    ∃ n : Nat, ∀ A : Nat → X → Prop, (∃ x, A 0 x) →
      (∀ j x y, A j x → Common.Shared K e x x y → A (j+1) y) →
      ∃ y, A n y ∧ NormLess (Links K) e N y ∧ SquareValue (Links K) e f y := by
  have eq : Equivalent (Links K) (Links K) := fun _ _ => Iff.rfl
  have q := Binary.reflect eq law
  have p := q.1.geometry.spine
  have anc := q.1.geometry.anchor
  have ab : Abelian (Links K) e f := (Binary.select _ q).2.2.1
  have ag := (Binary.unique q).mp ⟨eq,law⟩
  have same := ((Repeat.criterion K).mp law).2.2
  have ops := Seed.moves p.incidence p.moves
  have me := nonnegative p anc (depth_unit p)
  have key : ∃ n : Nat, ∀ A : Nat → X → Prop, (∃ x, A 0 x) →
      (∀ j x y, A j x → Common.Shared K e x x y → A (j+1) y) →
      ∃ y d, A n y ∧ Plus (Links K) e f N e d ∧ NormBelow (Links K) e f d y ∧
        NormBelow (Links K) e f e y ∧ SquareValue (Links K) e f y := by
    refine mark.induction (fun a => ∃ n : Nat, ∀ A : Nat → X → Prop, (∃ x, A 0 x) →
      (∀ j x y, A j x → Common.Shared K e x x y → A (j+1) y) →
      ∃ y d, A n y ∧ Plus (Links K) e f a e d ∧ NormBelow (Links K) e f d y ∧
        NormBelow (Links K) e f e y ∧ SquareValue (Links K) e f y) ?_ ?_
    · intro a ha
      refine ⟨1,?_⟩
      rintro A ⟨x,sx⟩ advance
      obtain ⟨_,_,pair,_⟩ := pair_value p x x
      obtain ⟨y,_,ky,_,ey,_,sy⟩ := cube_above p anc ab pair
      have k := (same _ _ _).mp ((ag _ _ _).mpr ky)
      exact ⟨y,e,advance 0 x y sx k,ops.commute p.origin (ops.plus_zero (.inl rfl) ha),ey,ey,sy⟩
    rintro a b _ ⟨n,ih⟩ inc
    refine ⟨n+1,?_⟩
    intro A start advance
    obtain ⟨x,d,sx,ad,dx,ex,sq⟩ := ih A start advance
    have step := (p.incidence.projective_plus p.moves _ _ _).mp inc
    have bx : NormBelow (Links K) e f b x := ops.single p.origin ad step ▸ dx
    have hx := norm_square_fixed p sq
    obtain ⟨t,xx⟩ := p.product hx.1 hx.1
    have xt := norm_mul p (unit_central ab) sq (p.unit_right hx.1) xx ex
    obtain ⟨y,c,ky,tc,ey,cy,sy⟩ := cube_above p anc ab (line_pair p hx.1 hx xx)
    obtain ⟨r,br⟩ := ops.sum_exists p.origin (b:=e) step.1 (.inl rfl)
    have rc := (norm_add_iff p (ops.commute p.origin br) (ops.commute p.origin tc)).mpr
      (norm_trans p anc bx xt)
    have k := (same _ _ _).mp ((ag _ _ _).mpr ky)
    exact ⟨y,r,advance n x y sx k,br,norm_trans p anc rc cy,ey,sy⟩
  obtain ⟨n,all⟩ := key
  refine ⟨n,?_⟩
  intro A start advance
  obtain ⟨y,d,sy,add,dy,_,sq⟩ := all A start advance
  have lt : NormLess (Links K) e N d :=
    ⟨(norm_test p anc _ _).mpr ⟨e,me,add⟩,(norm_strict p add).mpr p.unit⟩
  exact ⟨y,sy,norm_strict_left p anc lt dy,sq⟩

theorem no_ceiling (law : Repeat.Law K e f o) (mark : Mark (Links K) e N)
    (inh : ∃ x, S x) (keep : ∀ x y, S x → K x x y → S y) :
    ∃ y, S y ∧ NormLess (Links K) e N y ∧ SquareValue (Links K) e f y := by
  obtain ⟨_,cross⟩ := crosses law mark
  have ag := ((Repeat.criterion K).mp law).2.2
  exact cross (fun _ => S) inh (fun _ x y sx k => keep x y sx ((ag _ _ _).mpr k))

/-- The closed part of the generated state is proper, yet it exceeds every
    marked bound. A finite observation time witnesses each such excess. -/
theorem unbounded_generation (law : Repeat.Law K e f o) (mark : Mark (Links K) e N) :
    ∃ n y, Stage K n y ∧ NormLess (Links K) e N y ∧ SquareValue (Links K) e f y := by
  obtain ⟨n,cross⟩ := crosses law mark
  have ag := ((Repeat.criterion K).mp law).2.2
  exact ⟨n,cross (Stage K) ⟨o,((starts law).1 o).mpr rfl⟩
    (fun _ x y sx k => Or.inr ⟨x,x,sx,sx,(ag _ _ _).mpr k⟩)⟩

#print axioms crosses
#print axioms no_ceiling
#print axioms unbounded_generation
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Growth
