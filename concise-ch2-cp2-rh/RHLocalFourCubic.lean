import RHLocalFourReturn


set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.Double
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
open Concise.ClaudeModel Concise.ClaudeModel.Fld

variable {F : Type} [Fld F]
variable {a b c z : F}

/-- A single scalar relation. The two faces fix opposite output slots. -/
def S (z b a : F) := a = b * (((𝟙 + z) * (𝟙 + z)) * (𝟙 + z))

def compact (x y : Vec F) (a : F) := S (h4 x y) 𝟙 a

/-- Emit the blank only when the reversed equation has no solution. -/
def partner (x y : Vec F) (b : F) :=
  S (-(h4 x y)) b 𝟙 ∨ (b = 𝟘 ∧ ¬ ∃ c, S (-(h4 x y)) c 𝟙)

/-- The scalar in both faces is precisely the reversed reading of
    this cell, with its actual name on the reference direction. -/
theorem cubic_read (x y : Vec F) (z : F) :
    RawRead rel e4 y x (scale z e4) ↔ z = h4 x y := by
  constructor
  · intro r
    have eq := match_iff.mp r.2.1
    rw [h4_scale_right,show h4 (e4 : Vec F) e4 = 𝟙 from loop,mul1] at eq
    exact ((cjJ z).symm.trans (congrArg Fld.conj eq.symm)).trans (h4_swap y x).symm
  rintro rfl
  exact read_at y x _ (h4_swap x y)

theorem cubic_inverse (z : F) : (∃ b, S (-z) b 𝟙) ↔ z ≠ 𝟙 := by
  constructor
  · rintro ⟨u,eq⟩ rfl
    unfold S at eq
    rw [addN,Fld.mul_zero,Fld.mul_zero] at eq
    exact Fld.one_ne_zero eq
  intro nz
  have d : 𝟙 + -z ≠ 𝟘 := fun h => nz (neg_inj (neg_unique h))
  have n := ClaudeModel.mul_ne (ClaudeModel.mul_ne d d) d
  exact ⟨_,((mulC _ _).trans (mulI n)).symm⟩

theorem cubic_pole (z : F) : (¬ ∃ b, S (-z) b 𝟙) ↔ z = 𝟙 := by
  refine ⟨fun h => ?_,fun eq p => (cubic_inverse z).mp p eq⟩
  exact (Fld.dec z 𝟙).resolve_right (fun nz => h ((cubic_inverse z).mpr nz))

theorem cubic_unique (p : S (-z) b 𝟙) (q : S (-z) c 𝟙) : b = c := by
  have nz := (cubic_inverse z).mp ⟨b,p⟩
  have d : 𝟙 + -z ≠ 𝟘 := fun h => nz (neg_inj (neg_unique h))
  have n := ClaudeModel.mul_ne (ClaudeModel.mul_ne d d) d
  unfold S at p q
  exact ClaudeModel.mul_cancel n ((mulC _ b).trans (p.symm.trans (q.trans (mulC c _))))

theorem cubic_partner (x y : Vec F) (b : F) :
    partner x y b ↔ S (-(h4 x y)) b 𝟙 ∨ (b = 𝟘 ∧ rel x y) := by
  constructor
  · rintro (p|⟨h,q⟩)
    · exact .inl p
    exact .inr ⟨h,(cubic_pole _).mp q⟩
  rintro (p|⟨h,q⟩)
  · exact .inl p
  exact .inr ⟨h,(cubic_pole _).mpr q⟩

theorem cubic_recovery (x y : Vec F) : rel x y ↔ partner x y 𝟘 := by
  refine ⟨fun xy => (cubic_partner x y _).mpr (.inr ⟨rfl,xy⟩),?_⟩
  intro p
  rcases (cubic_partner x y _).mp p with bad|ok
  · unfold S at bad
    exact (Fld.one_ne_zero (bad.trans (Fld.zero_mul _))).elim
  exact ok.2

theorem partner_total (x y : Vec F) : ∃ b, partner x y b := by
  rcases Fld.dec (h4 x y) 𝟙 with eq|nz
  · exact ⟨𝟘,(cubic_recovery x y).mp eq⟩
  obtain ⟨c,h⟩ := (cubic_inverse _).mpr nz
  exact ⟨c,.inl h⟩

theorem partner_unique {x y : Vec F} (p : partner x y b) (q : partner x y c) : b = c := by
  rcases p with pb|⟨bz,n⟩
  · rcases q with qc|⟨_,m⟩
    · exact cubic_unique pb qc
    exact (m ⟨_,pb⟩).elim
  rcases q with qc|⟨cz,_⟩
  · exact (n ⟨_,qc⟩).elim
  exact bz.trans cz.symm

/-- Exact unit and reciprocal outputs are unique at every cell.
    A vanishing partner, including at a pole, recovers contact. -/
theorem cubic_faces (x y : Vec F) :
    ∃ a b, compact x y a ∧ partner x y b ∧
      (∀ u, compact x y u ↔ u = a) ∧ (∀ v, partner x y v ↔ v = b) ∧
      (rel x y ↔ b = 𝟘) := by
  obtain ⟨b,p⟩ := partner_total x y
  refine ⟨𝟙 * (((𝟙 + h4 x y) * (𝟙 + h4 x y)) * (𝟙 + h4 x y)),b,rfl,p,
    fun _ => Iff.rfl,fun v => ⟨fun q => partner_unique q p,?_⟩,?_⟩
  · rintro rfl
    exact p
  exact ⟨fun h => partner_unique p ((cubic_recovery x y).mp h),
    fun h => (cubic_recovery x y).mpr (h ▸ p)⟩

/-- One common reading determines both output names. No scalar
    is chosen separately for the two signs. -/
theorem cubic_shared (x y : Vec F) (a b : F) :
    (compact x y a ∧ partner x y b) ↔
      ∃ z, RawRead rel e4 y x (scale z e4) ∧ S z 𝟙 a ∧
        (S (-z) b 𝟙 ∨ (b = 𝟘 ∧ z = 𝟙)) := by
  constructor
  · rintro ⟨u,v⟩
    exact ⟨h4 x y,(cubic_read x y _).mpr rfl,u,(cubic_partner x y _).mp v⟩
  rintro ⟨z,r,u,v⟩
  have eq := (cubic_read x y z).mp r
  subst z
  exact ⟨u,(cubic_partner x y _).mpr v⟩

#print axioms S
#print axioms compact
#print axioms partner
#print axioms cubic_read
#print axioms cubic_inverse
#print axioms cubic_pole
#print axioms cubic_unique
#print axioms cubic_partner
#print axioms cubic_recovery
#print axioms partner_total
#print axioms partner_unique
#print axioms cubic_faces
#print axioms cubic_shared
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.Double
