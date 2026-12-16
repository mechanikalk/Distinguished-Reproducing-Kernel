import StreamSum

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.SectionLimit
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast ClaudeModel.SixPhase
variable {F : Type} [Fld F] {p q u v l m t w k : F} {a b c d x y z : F}

open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

open Probes (Entries)
open SectionBalance
variable {r s f g j l₁ l₂ : Nat → F}

/-- Fix a single comparison at tolerance one to bound the whole first tail. -/
theorem tail_bound (h : JointTail f g) :
    ∃ (m : Nat) (a : F), Cone a ∧ ∀ i, m ≤ i → Cone (a + -(f i*(f i)†)) := by
  obtain ⟨m,H⟩ := h 𝟙 cone_one Fld.one_ne_zero
  have hg : Cone (g m * (g m)†) := ⟨_,rfl⟩
  refine ⟨m,two*(𝟙 + g m * (g m)†),cone_prod cone_two (cone_join cone_one hg),?_⟩
  intro i hi
  have k := sum_slack (a:= f i + -(g m)) (b:=g m) (u:=𝟙) (v:=g m*(g m)†)
    (H i m hi (Nat.le_refl m)) (cone_diff _)
  rw [show f i + -(g m)+g m=f i by fring] at k
  exact k

/-- Adding both bounds and one avoids comparing two cone values. -/
theorem both_bounds (h : JointTail f g) (k : JointTail r s) :
    ∃ (m : Nat) (a : F), Cone a ∧ a≠𝟘 ∧
      ∀ i j, m ≤ i → m ≤ j → Cone (a + -(f i*(f i)†)) ∧ Cone (a + -(s j*(s j)†)) := by
  obtain ⟨m,a,ha,M⟩ := tail_bound h
  obtain ⟨n,b,hb,N⟩ := tail_bound (tail_flip k)
  refine ⟨m+n,𝟙+(a+b),cone_join cone_one (cone_join ha hb),
    cone_strict cone_one (cone_join ha hb) Fld.one_ne_zero,?_⟩
  intro i j hi hj
  have l : Cone (𝟙+(a+b) + -a) := by
    rw [show 𝟙+(a+b) + -a = 𝟙+b by fring]
    exact cone_join cone_one hb
  have u : Cone (𝟙+(a+b) + -b) := by
    rw [show 𝟙+(a+b) + -b = 𝟙+a by fring]
    exact cone_join cone_one ha
  exact ⟨cone_chain l (M i (Nat.le_trans (Nat.le_add_right m n) hi)),
    cone_chain u (N j (Nat.le_trans (Nat.le_add_left n m) hj))⟩

theorem scaled_slack (h : Cone (a + -(x*x†))) (k : NearSq y z b)
    (prod : a*b=t) : Cone (t + -((x*(y + -z))*(x*(y + -z))†)) := by
  rw [←prod,show a*b + -((x*(y + -z))*(x*(y + -z))†) =
      a*(b + -((y + -z)*(y + -z)†)) + (a + -(x*x†))*((y + -z)*(y + -z)†) by fring]
  exact cone_join (cone_prod (cone_up h ⟨_,rfl⟩) k) (cone_prod h ⟨_,rfl⟩)

theorem tail_mul (h : JointTail f g) (k : JointTail r s) :
    JointTail (fun n => f n * r n) (fun n => g n * s n) := by
  intro t ht nt
  obtain ⟨u,hu,nu,eq⟩ := split_tolerance ht nt
  obtain ⟨m,a,ha,na,M⟩ := both_bounds h k
  obtain ⟨d,hd,nd,prod⟩ := bound_quotient hu nu ha na
  obtain ⟨p,H⟩ := h d hd nd
  obtain ⟨q,K⟩ := k d hd nd
  have hm := Nat.le_add_right m (p+q)
  have hp := Nat.le_trans (Nat.le_add_right p q) (Nat.le_add_left (p+q) m)
  have hq := Nat.le_trans (Nat.le_add_left q p) (Nat.le_add_left (p+q) m)
  refine ⟨m+(p+q),?_⟩
  intro i j hi hj
  obtain ⟨l,u⟩ := M i j (Nat.le_trans hm hi) (Nat.le_trans hm hj)
  have left := scaled_slack l (K i j (Nat.le_trans hq hi) (Nat.le_trans hq hj)) prod
  have right := scaled_slack u (H i j (Nat.le_trans hp hi) (Nat.le_trans hp hj)) prod
  have both := sum_slack left right
  rw [eq,show f i*(r i + -s j) + s j*(f i + -g j) = f i*r i + -(g j*s j) by fring] at both
  exact both

#print axioms tail_bound
#print axioms both_bounds
#print axioms scaled_slack
#print axioms tail_mul
end Concise.FieldModel.SectionLimit
