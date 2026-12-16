import NativeJointOperatorScalarsCore
set_option genInjectivity false

/-! Generated operator actions preserve any compatible point embedding.
This generic transport uses only Init; no scalar readout or field is supplied. -/
namespace Concise.NativeJointOperatorIntertwining
open NativeJointOperatorScalarsCore
universe u v
variable {P : Type u} {Q : Type v}

structure Compatible (G : PointGroup P) (H : PointGroup Q)
    (J : QuarterTurn G) (K : QuarterTurn H) where
  map : P → Q
  map_zero : map G.zero = H.zero
  map_add : ∀ x y, map (G.add x y) = H.add (map x) (map y)
  map_neg : ∀ x, map (G.neg x) = H.neg (map x)
  map_turn : ∀ x, map (J.act x) = K.act (map x)

variable {G : PointGroup P} {H : PointGroup Q} {J : QuarterTurn G} {K : QuarterTurn H}

theorem action_intertwines (f : Compatible G H J K) (a : ScalarWord) (x : P) :
    f.map (ScalarWord.act G J a x) = ScalarWord.act H K a (f.map x) := by
  induction a generalizing x with
  | zero => exact f.map_zero
  | one => rfl
  | imag => exact f.map_turn x
  | neg a ih => exact (f.map_neg _).trans (congrArg H.neg (ih x))
  | add a b ha hb => exact (f.map_add _ _).trans (congrArgTwo H.add (ha x) (hb x))
  | mul a b ha hb => exact (ha _).trans (congrArg (ScalarWord.act H K a) (hb x))

theorem reflects_equivalence (f : Compatible G H J K)
    (hf : ∀ {x y}, f.map x = f.map y → x = y)
    {a b : ScalarWord} (h : ScalarWord.Equivalent H K a b) :
    ScalarWord.Equivalent G J a b := fun x => hf
  ((action_intertwines f a x).trans ((h (f.map x)).trans (action_intertwines f b x).symm))

end Concise.NativeJointOperatorIntertwining
