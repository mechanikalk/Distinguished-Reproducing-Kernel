import NativeAxisPack
import NativeAxisEquations

/-! Comparing search, coverage and lookup with numbered lists.
Matching a point word is faithful to the numbers and their order. -/
set_option genInjectivity false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Axis
open NativeIncidencePlane (Origin Radial Plus Times)
variable {X : Type} {Q : X → X → Prop} {e f i o x y z a b c d u v w t k l : X}
open NativeIncidencePlane (Numeral)
open NativeClosureProof (Table Rule)
variable {xs ys p : List Nat} {n m : Nat} {T : Table} {r : Rule}

open LocalCheck (includes fetch includes_iff)
variable (h : Frame Q e f i)
include h

theorem hit_iff (g : Pack Q e f xs x) (a : Numeral Q e f n y) :
    Hit Q e f y x ↔ n ∈ xs := by
  refine (g.member h (num_single h)).trans ⟨?_,fun m => ⟨n,m,a⟩⟩
  rintro ⟨j,m,b⟩
  exact (numeral_iff h b a).mp rfl ▸ m

theorem includes_test (a : Pack Q e f xs x) (b : Pack Q e f ys y) :
    Ready Q e f x y ↔ includes xs ys=true := by
  apply (ready_iff h (pack_tape b)).trans
  refine Iff.trans ?_ includes_iff.symm
  constructor
  · intro g n hn
    obtain ⟨_,k⟩ := number h n
    exact (hit_iff h a k).mp (g _ ((hit_iff h b k).mpr hn))
  · intro sub z seen
    obtain ⟨j,mem,num⟩ := (b.member h (num_single h)).mp seen
    exact (hit_iff h a num).mpr (sub j mem)

theorem listed_test (g : Book Q e f T t) (a : Row Q e f r z) :
    Hit Q e f z t ↔ r ∈ T := by
  refine (g.member h (row_single h)).trans ⟨?_,fun m => ⟨r,m,a⟩⟩
  rintro ⟨s,m,b⟩
  exact row_unique h s r z b a ▸ m

theorem locate_count (g : Locate Q e f t x z) (tape : Book Q e f T t) :
    ∃ n r, Numeral Q e f n x ∧ fetch T n=some r ∧ Row Q e f r z := by
  refine g (fun t x => ∀ T, Book Q e f T t →
    ∃ n r, Numeral Q e f n x ∧ fetch T n=some r ∧ Row Q e f r z) ?_ ?_ T tape
  · intro b a o c ho T table
    cases table with
    | empty hz => exact False.elim (c.fresh h hz)
    | push row _ d =>
      obtain ⟨rfl,rfl⟩ := cell_injective h c d
      exact ⟨0,_,ho,rfl,row⟩
  · intro _ _ _ _ _ c s ih _ table
    cases table with
    | empty hz => exact False.elim (c.fresh h hz)
    | push _ tail d =>
      obtain ⟨rfl,rfl⟩ := cell_injective h c d
      obtain ⟨n,r,nu,found,row⟩ := ih _ tail
      exact ⟨n.succ,r,⟨_,nu,s⟩,found,row⟩

theorem locate_iff (tape : Book Q e f T t) (key : Numeral Q e f n k) :
    Locate Q e f t k z ↔ ∃ r, fetch T n=some r ∧ Row Q e f r z := by
  constructor
  · intro g
    obtain ⟨_,r,nu,found,enc⟩ := locate_count h g tape
    obtain rfl := (numeral_iff h nu key).mp rfl
    exact ⟨r,found,enc⟩
  · intro ok
    induction tape generalizing n k with
    | empty =>
      obtain ⟨_,eq,_⟩ := ok
      change none=some _ at eq
      cases eq
    | @push a as u v w row _ c ih =>
      revert key ok
      refine Nat.rec (motive := fun j => Numeral Q e f j k →
        (∃ r, fetch (a::as) j=some r ∧ Row Q e f r z) → Locate Q e f w k z) ?_ ?_ n
      · rintro ho ⟨b,eq,g⟩
        obtain rfl := Option.some.inj (show some a=some b from eq)
        obtain rfl := row_single h _ _ _ row g
        exact fun _ base _ => base _ _ _ c ho
      · rintro _ _ ⟨_,m,s⟩ eq
        exact fun P base step => step _ _ _ _ _ c s (ih m eq P base step)

#print axioms includes_test
#print axioms locate_iff
end Concise.NativeIncidenceDiagram.LocalBook.Axis
