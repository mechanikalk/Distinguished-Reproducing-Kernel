import NativeAxisCompare
import NativeAxisReach

/-! The expression on the left in each comparison is interpreted
entirely on the axis. Only the right side uses the old proof checker. -/
set_option genInjectivity false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Axis
open NativeIncidencePlane (Origin Radial Plus Times)
variable {X : Type} {Q : X → X → Prop} {e f i o x y z a b c d u v w t k l : X}
open NativeIncidencePlane (Numeral)
open NativeClosureProof (Table Rule)
variable {xs ys p : List Nat} {n m : Nat} {T : Table} {r : Rule}

open LocalCheck (check)
variable (h : Frame Q e f i)
include h

theorem replay_iff (manual : Book Q e f T t) (a : Pack Q e f xs x)
    (b : Pack Q e f ys y) (keys : Pack Q e f p k) :
    Accept Q e f t x y k ↔ check T (xs,ys) p=true := by
  induction keys generalizing x xs with
  | empty ho => exact (accept_empty h ho).trans (includes_test h a b)
  | push key _ c ih =>
    apply (accept_cell h c).trans
    refine Iff.trans ?_ PointCheck.numbered_step.symm
    constructor
    · rintro ⟨_,_,_,_,loc,line,ready,out,next⟩
      obtain ⟨r,fetch,_,_,ins,v,row⟩ := (locate_iff h manual key).mp loc
      obtain ⟨rfl,rfl⟩ := cell_injective h line row
      exact ⟨r,fetch,(includes_test h a ins).mp ready,(ih (.push v a out)).mp next⟩
    · rintro ⟨r,fetch,ready,next⟩
      obtain ⟨z,l,_⟩ := row h r
      have loc := (locate_iff h manual key).mpr ⟨r,fetch,l⟩
      obtain ⟨_,_,ins,v,line⟩ := l
      obtain ⟨_,out⟩ := cell_exists h line.2.1 (a.mark h)
      exact ⟨z,_,_,_,loc,line,(includes_test h a ins).mpr ready,out,(ih (.push v a out)).mpr next⟩

theorem successful (ok : Accept Q e f t x y k) :
    ∃ p, Pack Q e f p k ∧ ∀ q, Pack Q e f q k → q=p := by
  obtain ⟨_,run,_⟩ := ok
  obtain ⟨p,g⟩ := read_tape run.tape
  exact ⟨p,g,fun _ b => pack_unique h b g⟩

theorem accepts_iff (manual : Book Q e f T t) (a : Pack Q e f xs x) (b : Pack Q e f ys y) :
    (∃ k, Accept Q e f t x y k) ↔ ∃ p, check T (xs,ys) p=true := by
  constructor
  · rintro ⟨_,ok⟩
    obtain ⟨p,c,_⟩ := successful h ok
    exact ⟨p,(replay_iff h manual a b c).mp ok⟩
  · rintro ⟨p,ok⟩
    obtain ⟨_,g⟩ := pack h p
    exact ⟨_,(replay_iff h manual a b g).mpr ok⟩

theorem entails_iff (manual : Book Q e f T t) (a : Pack Q e f xs x) (b : Pack Q e f ys y) :
    Entails Q e f t x y ↔ NativeClosureProof.Entails T (xs,ys) :=
  (intrinsic h (book_manual manual) (pack_tape a) (pack_tape b)).symm.trans
    ((accepts_iff h manual a b).trans (ReplayRules.check_iff T _))

#print axioms replay_iff
#print axioms successful
#print axioms accepts_iff
#print axioms entails_iff
end Concise.NativeIncidenceDiagram.LocalBook.Axis
