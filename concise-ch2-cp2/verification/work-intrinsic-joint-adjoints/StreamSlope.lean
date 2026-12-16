import StreamBase

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.SectionLimit
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast ClaudeModel.SixPhase
variable {F : Type} [Fld F] {p q u l t x y : F} {f g : Nat → F}

open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

open Probes (Entries)
open SectionBalance

/-- The squared separation in a subinterval of [0,1] is bounded by its width.
    With width w and difference d, use w-d² = (1-w)w + (w-d)(w+d). -/
theorem bracket_near (hl : Cone l) (cap : Cone (𝟙 + -u)) (ht : Cone (t + -(u + -l)))
    (xl : Cone (x + -l)) (ux : Cone (u + -x)) (yl : Cone (y + -l)) (uy : Cone (u + -y)) :
    NearSq x y t := by
  unfold NearSq
  apply cone_chain ht
  rw [cjA,cjN,cone_fixed (cone_up xl hl),cone_fixed (cone_up yl hl)]
  rw [show (u + -l) + -((x + -y)*(x + -y)) =
    ((𝟙 + -u) + l)*(u + -l) + ((u + -x) + (y + -l))*((u + -y) + (x + -l)) by fring]
  exact cone_join (cone_prod (cone_join cap hl) (cone_chain ux xl))
    (cone_prod (cone_join ux yl) (cone_join uy xl))

/-- Any two sequences inside their respective stage intervals have a joint tail,
    even when their indices advance independently. -/
theorem tail_enclosed (uniq : Range.Unique (Entries (compactPoint (F:=F))))
    (hq : Cone q) (small : Cone (𝟙 + -q))
    (hf : ∀ i, Cone (f i + -(limitsAt q i).2) ∧ Cone ((limitsAt q i).1 + -f i))
    (hg : ∀ j, Cone (g j + -(limitsAt q j).2) ∧ Cone ((limitsAt q j).1 + -g j)) :
    JointTail f g := by
  intro t ht nt
  obtain ⟨n,k⟩ := eventual_gap uniq hq small cone_one ht nt
  have bound := k n (Nat.le_refl n)
  rw [one_mul] at bound
  refine ⟨n,?_⟩
  intro i j hi hj
  obtain ⟨li,ui⟩ := slope_later hq small hi
  obtain ⟨lj,uj⟩ := slope_later hq small hj
  exact bracket_near (slope_facts hq n).2.1 (slope_order hq small n).2 bound
    (cone_chain (hf i).1 li) (cone_chain ui (hf i).2)
    (cone_chain (hg j).1 lj) (cone_chain uj (hg j).2)

theorem tail_columns (uniq : Range.Unique (Entries (compactPoint (F:=F)))) (v : Pt F) :
    JointTail (fun n => (limitsAt (invDiag v) n).2) (fun n => (limitsAt (invDiag v) n).1) := by
  obtain ⟨hq,small,_⟩ := inv_data v
  exact tail_enclosed uniq hq small
    (fun n => ⟨cone_diff _, (slope_order hq small n).1⟩)
    (fun n => ⟨(slope_order hq small n).1,cone_diff _⟩)

theorem tail_between (uniq : Range.Unique (Entries (compactPoint (F:=F)))) {v : Pt F}
    (hit : Between (invDiag v) p) :
    JointTail (fun n => (limitsAt (invDiag v) n).2) (fun _ => p) := by
  obtain ⟨hq,small,_⟩ := inv_data v
  exact tail_enclosed uniq hq small
    (fun n => ⟨cone_diff _, (slope_order hq small n).1⟩) hit

#print axioms bracket_near
#print axioms tail_enclosed
#print axioms tail_columns
#print axioms tail_between
end Concise.FieldModel.SectionLimit
