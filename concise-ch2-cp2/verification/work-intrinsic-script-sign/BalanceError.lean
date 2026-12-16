import BalanceNesting

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.SectionBalance
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast ClaudeModel.SixPhase
variable {F : Type} [Fld F] {p q u v l m t w : F} {a b c d x y z : F}

open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

open Probes (Entries)

open SectionArch

/-- If the normalized columns enclose p, the square of its residual
    is bounded by the width. No linear order is used. -/
theorem enclosed_error (hu : Cone u) (hl : Cone l) (cap : Cone (𝟙 + -u))
    (lo : Cone (p + -l)) (hi : Cone (u + -p)) (prod : u*l=q) :
    Cone ((u + -l) + -((p*p + -q)*(p*p + -q)†)) := by
  have hp := cone_up lo hl
  let g := u + -l
  let e := p*p + -q
  have pos : Cone g := cone_chain hi lo
  have efix : e†=e := by
    unfold e
    rw [cjA,cjN,cjM,cone_fixed hp,cone_fixed (prod ▸ cone_prod hu hl : Cone q)]
  have minus : Cone (g + -e) := by
    have eq : g + -e = (𝟙 + -u)*g + (u + -p)*(u+p) := by
      unfold g e
      rw [←prod]
      fring
    rw [eq]
    exact cone_join (cone_prod cap pos) (cone_prod hi (cone_join hu hp))
  have plus : Cone (g + e) := by
    have eq : g + e = (𝟙 + -l)*g + (p + -l)*(p+l) := by
      unfold g e
      rw [←prod]
      fring
    rw [eq]
    exact cone_join (cone_prod (cone_chain cap pos) pos) (cone_prod lo (cone_join hp hl))
  change Cone (g + -(e*e†))
  rw [efix,show g + -(e*e) = (𝟙 + -u + l)*g + (g + -e)*(g+e) by unfold g; fring]
  exact cone_join (cone_prod (cone_join cap hl) pos) (cone_prod minus plus)

theorem error_rate (n : Nat) (h : Cone (𝟙 + -((SectionArch.mark n+𝟙)*a)))
    (f : Cone (a + -b)) (ha : Cone a) : Cone (𝟙 + -(SectionArch.mark n*b)) := by
  have eq : 𝟙 + -(SectionArch.mark n*b) = (𝟙 + -((SectionArch.mark n+𝟙)*a)) +
      (SectionArch.mark n*(a + -b) + a) := by fring
  rw [eq]
  exact cone_join h (cone_join (cone_prod (mark_norm F n) f) ha)

/-- The estimate applies to every stage separately. Neither a limit
    point nor agreement of different stages is presumed. -/
theorem column_accuracy (hq : Cone q) (small : Cone (𝟙 + -q)) (n : Nat)
    (lo : Cone (p + -(limitsAt q n).2)) (hi : Cone ((limitsAt q n).1 + -p)) :
    Cone (𝟙 + -(SectionArch.mark n*((p*p + -q)*(p*p + -q)†))) := by
  obtain ⟨hu,hl,_,_,_,prod⟩ := slope_facts hq n
  obtain ⟨gap,cap⟩ := slope_order hq small n
  exact error_rate n (slope_rate hq small n) (enclosed_error hu hl cap lo hi prod) gap

/-- The first resolution and every later resolution use the same point. -/
def Between (q p : F) := ∀ n, Cone (p + -(limitsAt q n).2) ∧ Cone ((limitsAt q n).1 + -p)

theorem meeting_root (uniq : Range.Unique (Entries (compactPoint (F:=F))))
    (hq : Cone q) (small : Cone (𝟙 + -q)) (fit : Between q p) :
    Cone p ∧ p*p=q := by
  have hp := cone_up (fit 0).1 (slope_facts hq 0).2.1
  let e := p*p + -q
  have z : e*e†=𝟘 := mark_arch uniq ⟨e,rfl⟩
    (fun n => column_accuracy hq small n (fit n).1 (fit n).2)
  have ze : e=𝟘 := (Fld.aniso e 𝟘 (by change e*e† + 𝟘*𝟘† = 𝟘; rw [z,zero_mul,add0])).1
  exact ⟨hp,neg_inj (neg_unique ze).symm⟩

#print axioms enclosed_error
#print axioms error_rate
#print axioms column_accuracy
#print axioms Between
#print axioms meeting_root
end Concise.FieldModel.SectionBalance
