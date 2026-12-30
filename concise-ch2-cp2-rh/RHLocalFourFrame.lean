import RHLocalFourLine

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.Double
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
open Concise.ClaudeModel Concise.ClaudeModel.Fld


variable {F : Type} [Fld F] {i : F}

/-- The perpendicular change acts on each plane separately. -/
noncomputable def turn (x : Vec F) : Vec F :=
  ((x.1.2†,-(x.1.1†)),(x.2.2†,-(x.2.1†)))

theorem turn_half (x : Vec F) : turn (turn x) = scale (-𝟙) x :=
  veq (pair_eq (by fring [turn,scale,sm]) (by fring [turn,scale,sm]))
    (pair_eq (by fring [turn,scale,sm]) (by fring [turn,scale,sm]))

theorem turn_four (x : Vec F) : turn (turn (turn (turn x))) = x := by
  have sq : (-𝟙 : F) * -𝟙 = 𝟙 := by fring
  rw [turn_half,turn_half,scale_mul,sq,scale_one]

theorem turn_reverse (x y : Vec F) : h4 (turn x) (turn y) = h4 y x := by
  fring [turn,h4,h]

theorem across : (e4 : Vec F) = turn f4 :=
  veq (pair_eq (by fring [turn,e4,f4,pe,pf]) (by fring [turn,e4,f4,pe,pf]))
    (pair_eq (by fring [turn,e4,f4,po]) (by fring [turn,e4,f4,po]))

theorem rotation : hs_perp_motion (rel (F := F)) (fun x y => y = turn x) := by
  refine ⟨⟨fun x => ⟨_,rfl⟩,fun u => ⟨turn (turn (turn u)),(turn_four u).symm⟩,?_⟩,?_⟩
  · rintro x y u v rfl rfl
    exact ⟨fun xy => (turn_reverse x y).trans (symmetric _ _ xy),
      fun xy => symmetric _ _ ((turn_reverse x y).symm.trans xy)⟩
  rintro x u rfl y yx hit
  have live : y ≠ zero4 := fun eq => origin.mpr eq _ hit
  obtain ⟨a,eq⟩ := (axis live).mp (frame_direction.mpr yx)
  have z : h4 y (turn (scale a y)) = 𝟘 := by fring [h4,h,turn,scale,sm]
  cases eq
  exact Fld.one_ne_zero ((show h4 y (turn (scale a y)) = 𝟙 from hit).symm.trans z)

/-- Shifting by the first direction preserves all forward equalities. -/
def step (x y : Vec F) := y = add x e4

theorem forward : ∃ M y, ContactForward (rel (F := F)) f4 M ∧ M f4 y ∧ rel y e4 := by
  refine ⟨step,add f4 e4,⟨fun x => ⟨_,rfl⟩,?_,?_⟩,rfl,?_⟩
  · intro k x y u v live xu yv same
    have nk : k ≠ zero4 := fun z => live (origin.mpr z)
    have eq := (agreement nk).mp ((frame_directional symmetric).mpr same)
    change u = add x e4 at xu
    change v = add y e4 at yv
    cases xu
    cases yv
    apply (frame_directional symmetric).mp
    apply (agreement nk).mpr
    rw [h4_add,h4_add,eq]
  · intro x y xy
    have nf : (f4 : Vec F) ≠ zero4 := fun z => pf_ne (congrArg Prod.fst z)
    change y = add x e4 at xy
    cases xy
    apply (frame_directional symmetric).mp
    apply (agreement nf).mpr
    rw [h4_add,orthogonal,add0]
  unfold rel
  fring [h4,h,add,ad,e4,f4,pe,pf,po]

/-- The first two coordinates cannot detect the third one. -/
theorem not_separate : ¬ ∀ x y : Vec F, Contact.Agree rel e4 x y →
    Contact.Agree rel f4 x y → Contact.Row rel x y := by
  intro both
  have ne : (e4 : Vec F) ≠ zero4 := fun z => pe_ne (congrArg Prod.fst z)
  have nf : (f4 : Vec F) ≠ zero4 := fun z => pf_ne (congrArg Prod.fst z)
  have eq := both (po,pe) zero4
    ((agreement ne).mpr (by fring [h4,h,e4,zero4,po,pe]))
    ((agreement nf).mpr (by fring [h4,h,f4,zero4,po,pe,pf]))
  exact pe_ne (congrArg Prod.snd (row_iff.mp eq))

/-- The scalar quarter-turn acts in all four coordinates. -/
def quarter (i : F) (x y : Vec F) := y = scale i x

theorem quarter_half (sq : i * i = -𝟙) (x : Vec F) :
    scale i (scale i x) = scale (-𝟙) x := by rw [scale_mul,sq]

theorem quarter_four (sq : i * i = -𝟙) (x : Vec F) :
    scale i (scale i (scale i (scale i x))) = x := by
  rw [quarter_half sq,quarter_half sq,scale_mul,show (-𝟙 : F) * -𝟙 = 𝟙 by fring,scale_one]

theorem quarter_keep (sq : i * i = -𝟙) (sk : i† = -i) (x y : Vec F) :
    h4 (scale i x) (scale i y) = h4 x y := by
  rw [h4_scale,h4_scale_right,sk,← mulA,mul_neg,sq,neg_neg,one_mul]

theorem quarter_skew (sk : i† = -i) (x y : Vec F) :
    h4 (scale i x) y + h4 x (scale i y) = 𝟘 := by
  rw [h4_scale,h4_scale_right,sk,neg_mul,addN]

theorem quarter_self (sq : i * i = -𝟙) (x y : Vec F) :
    h4 (scale i (scale i x)) y = h4 x (scale i (scale i y)) := by
  rw [quarter_half sq,quarter_half sq,h4_scale,h4_scale_right,cjN,cj1]

theorem turn_oppose (sk : i† = -i) (x : Vec F) :
    turn (scale i x) = scale (-𝟙) (scale i (turn x)) := by
  have eq : turn (scale i x) = scale i† (turn x) := by
    apply veq <;> apply pair_eq <;> fring [turn,scale,sm]
  rw [eq,sk,scale_mul,neg_mul,one_mul]

theorem quarter_pair (sq : i * i = -𝟙) (sk : i† = -i) :
    Contact.Paired rel (quarter i) (quarter i) := by
  have stay (k x : Vec F) (h : Contact.A rel k x) : Contact.A rel k (scale i x) := by
    rcases Fld.dec (h4 k k) 𝟘 with z|n
    · exact .inr (fun ⟨t,hit,_⟩ => origin.mpr (h4_definite z) t hit)
    have nk : k ≠ zero4 := fun eq => n ((congrArg (fun t => h4 t k) eq).trans (h4_zero k))
    obtain ⟨a,rfl⟩ := (axis nk).mp h
    exact (axis nk).mpr ⟨i * a,scale_mul _ _ _⟩
  have motion : Contact.Motion rel (quarter i) := by
    refine ⟨fun x => ⟨_,rfl⟩,fun u => ⟨_,(quarter_four sq u).symm⟩,?_⟩
    intro x y xy k
    change y = scale i x at xy
    cases xy
    refine ⟨stay k x,?_⟩
    intro h
    have t := stay k _ (stay k _ (stay k _ h))
    rw [quarter_four sq] at t
    exact t
  refine ⟨motion,motion,?_⟩
  intro x y u v xu yv
  change u = scale i x at xu
  change v = scale i y at yv
  cases xu
  cases yv
  exact ⟨fun hit => (quarter_keep sq sk x y).trans hit,
    fun hit => (quarter_keep sq sk x y).symm.trans hit⟩

theorem cycle (sq : i * i = -𝟙) (sk : i† = -i) :
    ∃ H v n b, Contact.Paired rel H H ∧ H (e4 : Vec F) v ∧ H v n ∧ H n b ∧ H b e4 ∧
      ¬ Contact.Row rel e4 n := by
  refine ⟨quarter i,scale i e4,scale i (scale i e4),scale i (scale i (scale i e4)),
    quarter_pair sq sk,rfl,rfl,rfl,(quarter_four sq e4).symm,?_⟩
  intro same
  have h : h4 (scale i (scale i e4)) e4 = 𝟙 := (same e4).mp loop
  rw [quarter_half sq,h4_scale,show h4 (e4 : Vec F) e4 = 𝟙 from loop,mul1] at h
  exact one_ne_neg_one h.symm

#print axioms turn
#print axioms turn_half
#print axioms turn_four
#print axioms turn_reverse
#print axioms across
#print axioms rotation
#print axioms step
#print axioms forward
#print axioms not_separate
#print axioms quarter
#print axioms quarter_half
#print axioms quarter_four
#print axioms quarter_keep
#print axioms quarter_skew
#print axioms quarter_self
#print axioms turn_oppose
#print axioms quarter_pair
#print axioms cycle
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.Double
