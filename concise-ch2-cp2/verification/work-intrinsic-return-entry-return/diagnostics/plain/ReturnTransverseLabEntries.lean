import ReturnTransverseLabConverse
set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace Concise.TransverseLab
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Joint Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same)
open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open EdgeTest Positive ScriptSign ReversalAxis

variable {F : Type} [Skew F]

variable {x y u v : Pt F}

/-- A zero entry returns no positive reading. Every other entry has
a positive reading with a unique scalar multiplier. -/
theorem entry_inclusion :
    (∀ P J, pmv_pair Q P J → (∃ z, P x z ∧ Q z y) → ∃ w, P u w ∧ Q w v) ↔
      h x y = 𝟬 ∨ h x y = h u v := by
  constructor
  · intro read
    rcases Skew.dec (h x y) 𝟬 with zero|live
    · exact .inl zero
    let a := -Skew.inv (h x y)
    have aa : a * h x y = -𝟭 := by unfold a; rw [neg_mul,invM live]
    have na : a ≠ 𝟬 := fun z =>
      minus_live (aa.symm.trans ((congrArg (fun c => c * h x y) z).trans (zero_mul _)))
    have hit : Q (sm a x) y := (h_left a x y).trans aa
    obtain ⟨w,uw,wv⟩ := read _ _ (pmv_of (scalar_pair na)) ⟨_,rfl,hit⟩
    change sm a u = w at uw
    subst w
    exact .inr (mul_cancel na (aa.trans (Eq.trans (Eq.symm wv) (h_left a u v))))
  rintro val P J pair ⟨z,xz,zy⟩
  obtain ⟨s,step,f,D,q,d,r,_⟩ := contact_base (F:=F)
  have off := ge_off s (pmv_live d (ex_live_e s step)) q
  obtain ⟨a,_,m⟩ := paired_scalar (pmv_reflect s (pmv_axis r) off pair)
  have hit : a*h x y = -𝟭 := (h_left a x y).symm.trans
    (Eq.trans (congrArg (fun k => h k y) (m x z xz).symm) zy)
  rcases val with zero|eq
  · rw [zero,mul_zero] at hit
    exact (minus_live hit.symm).elim
  obtain ⟨w,uw⟩ := pair.1.1 u
  refine ⟨w,uw,?_⟩
  change h w v = -𝟭
  rw [m _ _ uw,h_left,← eq,hit]

/-- The complete family of positive readings distinguishes every
Hermitian comparison value, including zero. -/
theorem entry_agreement :
    (∀ P J, pmv_pair Q P J → ((∃ z, P x z ∧ Q z y) ↔ ∃ w, P u w ∧ Q w v)) ↔
      h x y = h u v := by
  constructor
  · intro read
    rcases (entry_inclusion (x:=x) (y:=y) (u:=u) (v:=v)).mp
      (fun P J p => (read P J p).mp) with a|eq
    · rcases (entry_inclusion (x:=u) (y:=v) (u:=x) (v:=y)).mp
        (fun P J p => (read P J p).mpr) with b|eq
      · exact a.trans b.symm
      exact eq.symm
    exact eq
  intro eq P J p
  exact ⟨entry_inclusion.mpr (.inr eq) P J p,
    entry_inclusion.mpr (.inr eq.symm) P J p⟩

/-- Every comparison value occurs already on the reference row. -/
theorem entry_at_reference (a : F) : h pe (a⁎,𝟬) = a := by
  rw [← h_sym,h_e,cjJ]

theorem entry_conjugate (a : F) (x y : Pt F) :
    h (sm a x) (sm (Skew.inv a)⁎ y) = a * h x y * Skew.inv a := by
  rw [h_left,h_right,cjJ,mulA]

/-- A pair preserving positive incidence can change the full comparison
value. The same conjugation acts on all entries simultaneously. -/
theorem entry_transport {A B : Pt F → Pt F → Prop} (p : pmv_pair Q A B) :
    ∃ a : F, a ≠ 𝟬 ∧ ∀ x y u v, A x u → B y v →
      h u v = a * h x y * Skew.inv a := by
  obtain ⟨s,step,f,D,q,d,r,_⟩ := contact_base (F:=F)
  have off := ge_off s (pmv_live d (ex_live_e s step)) q
  have pair := pmv_reflect s (pmv_axis r) off p
  obtain ⟨a,na,m⟩ := paired_scalar pair
  refine ⟨a,na,?_⟩
  intro x y u v xu yv
  have eq : v = sm (Skew.inv a)⁎ y := by
    apply row_eq
    intro w
    obtain ⟨t,tw⟩ := p.1.2.1 w
    have both := (pair.2.2 tw yv).symm.trans (paired na t y)
    rw [← m _ _ tw] at both
    exact ⟨fun k => sym _ _ (both.mp (sym _ _ k)),fun k => sym _ _ (both.mpr (sym _ _ k))⟩
  rw [eq,m _ _ xu,entry_conjugate]

/-- Preserving all positive readings at one entry under every paired
action is equivalent to centrality of its value. -/
theorem entry_central :
    (∀ A B, pmv_pair Q A B → ∀ u v, A x u → B y v →
      ∀ P J, pmv_pair Q P J → (∃ z, P x z ∧ Q z y) → ∃ w, P u w ∧ Q w v) ↔
    ∀ a : F, a * h x y = h x y * a := by
  constructor
  · intro preserve a
    rcases Skew.dec a 𝟬 with zero|na
    · rw [zero,zero_mul,mul_zero]
    have read := preserve _ _ (pmv_of (scalar_pair na)) (sm a x) (sm (Skew.inv a)⁎ y) rfl rfl
    rcases (entry_inclusion (x:=x) (y:=y) (u:=sm a x) (v:=sm (Skew.inv a)⁎ y)).mp read with z|eq
    · rw [z,mul_zero,zero_mul]
    rw [entry_conjugate] at eq
    have residue := congrArg (fun c => c*a) eq
    change h x y * a = a * h x y * Skew.inv a * a at residue
    rw [mulA (a * h x y), invM na,mul1] at residue
    exact residue.symm
  intro comm A B p u v xu yv
  obtain ⟨a,na,m⟩ := entry_transport p
  apply entry_inclusion.mpr
  right
  rw [m x y u v xu yv,comm a,mulA,mulI na,mul1]

#print axioms entry_inclusion
#print axioms entry_agreement
#print axioms entry_at_reference
#print axioms entry_conjugate
#print axioms entry_transport
#print axioms entry_central
end Concise.TransverseLab
