import RayModels

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 15000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.SectionArch
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast
open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Probes (Entries)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)

variable {F : Type} [Fld F] {w : F}

/-- Coordinates of successive marks on the recovered axis. -/
def mark (n : Nat) : F :=
  Nat.rec (motive := fun _ => F) 𝟘 (fun _ a => a + 𝟙) n

theorem mark_zero (F : Type) [Fld F] : (mark 0 : F) = 𝟘 := rfl

theorem mark_succ (F : Type) [Fld F] (n : Nat) :
    (mark n.succ : F) = mark n + 𝟙 := rfl

theorem mark_norm (F : Type) [Fld F] (n : Nat) : ∃ b : F, b*b† = mark n := by
  induction n with
  | zero => exact ⟨𝟘,zero_mul _⟩
  | succ k ih =>
    obtain ⟨b,h⟩ := ih
    obtain ⟨c,t⟩ := Fld.pyth b 𝟙
    refine ⟨c,t.trans ?_⟩
    change b*b† + 𝟙*𝟙† = (mark k.succ : F)
    rw [h,cj1,mul1,mark_succ]

/-- Exactly the iterated unit marks appear on the comparison axis. -/
theorem mark_recovered (x : Pt F) :
    Mark (Links (Entries (compactPoint (F:=F)))) pe x ↔
      ∃ n : Nat, x = (mark n,𝟘) := by
  have d := model_tests F
  have eq := (ReflectionExamples.model_frame F).2
  have p := (move_tests d eq).1.geometry.spine
  constructor
  · intro h
    refine h (fun y => ∃ n : Nat, y=(mark n,𝟘)) (fun _ z => ⟨0,p.pin z⟩) ?_
    rintro _ y ⟨n,rfl⟩ s
    exact ⟨n.succ,(model_plus_iff (mark n) 𝟙 y).mp ((gap_plus d eq _ _ _).mpr
      ((p.incidence.projective_plus p.moves _ _ _).mp s))⟩
  rintro ⟨n,rfl⟩
  induction n with
  | zero => exact .zero p.origin
  | succ k ih => exact ih.step ((p.incidence.projective_plus p.moves _ _ _).mpr
      ((gap_plus d eq _ _ _).mp (model_plus (mark k) 𝟙)))

/-- Radial uniqueness bounds each represented norm with an actual norm
    as slack. This uses no choice of a common bound function. -/
theorem mark_bound_norm (uniq : Range.Unique (Entries (compactPoint (F:=F)))) (a : F) :
    ∃ (n : Nat) (b : F), a*a† + b*b† = mark n := by
  have d := model_tests F
  obtain ⟨r,eq⟩ := ReflectionExamples.model_frame F
  have star := (gap_adjoint d eq _ _).mp (model_adjoint a)
  have mult := (gap_times d eq _ _ _).mp (model_times a a†)
  obtain ⟨m,mm,_,⟨v,u,adj,prod⟩,sum⟩ :=
    (Range.unique_bound r).mp uniq _ ⟨_,_,star,mult⟩
  obtain ⟨n,rfl⟩ := (mark_recovered m).mp mm
  have va := (gap_adjoint d eq _ _).mpr adj
  obtain ⟨b,rfl⟩ := (model_axis_iff v).mp va.radial
  obtain rfl := (model_adjoint_iff b u).mp va
  obtain rfl := (model_times_iff b b† _).mp ((gap_times d eq _ _ _).mpr prod)
  have add := (model_plus_iff (a*a†) (b*b†) _).mp ((gap_plus d eq _ _ _).mpr sum)
  exact ⟨n,b,congrArg Prod.fst add.symm⟩

/-- A norm which fits n times below the unit for every mark vanishes.
    The successor of a bound for its reciprocal suffices. -/
theorem mark_arch (uniq : Range.Unique (Entries (compactPoint (F:=F))))
    (nw : ∃ a : F, a*a† = w)
    (small : ∀ n : Nat, ∃ b : F, b*b† = 𝟙 + -(mark n * w)) : w = 𝟘 := by
  obtain ⟨a,rfl⟩ := nw
  rcases Fld.dec a 𝟘 with az|na
  · rw [az,zero_mul]
  obtain ⟨n,b,bound⟩ := mark_bound_norm uniq (Fld.inv a)
  obtain ⟨c,slack⟩ := small n.succ
  obtain ⟨u,pair⟩ := Fld.pyth (a*b) c
  change u*u† = (a*b)*(a*b)† + c*c† at pair
  have cancel : a*a† + u*u† = 𝟘 := by
    rw [pair,slack,mark_succ,← bound]
    refine Eq.trans (b := 𝟙 + -((a * Fld.inv a) * (a * Fld.inv a)†)) ?_ ?_
    · fring
    rw [mulI na,cj1,mul1,addN]
  exact (na (Fld.aniso a u cancel).1).elim

#print axioms mark
#print axioms mark_zero
#print axioms mark_succ
#print axioms mark_norm
#print axioms mark_recovered
#print axioms mark_bound_norm
#print axioms mark_arch
end Concise.FieldModel.SectionArch
