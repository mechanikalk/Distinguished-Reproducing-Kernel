def tyName : Ty → M String
  | .scalar => data "Ty" ".scalar"
  | .boolean => data "Ty" ".boolean"
  | .index => data "Ty" ".index"
  | .prod a b => do
      let a ← tyName a
      let b ← tyName b
      data "Ty" ("(.prod " ++ a ++ " " ++ b ++ ")")
  | .arrow a b => do
      let a ← tyName a
      let b ← tyName b
      data "Ty" ("(.arrow " ++ a ++ " " ++ b ++ ")")
  | .list a => do
      let a ← tyName a
      data "Ty" ("(.list " ++ a ++ ")")

def gammaName (Γ : List Ty) : M String := do
  let names ← Γ.mapM tyName
  data "List Ty" ("[" ++ String.intercalate ", " names ++ "]")

def stringApp (tag : String) (args : List String) : String :=
  (app tag (args.map atom)).1

partial def termName (Γ : List Ty) (a : Ty) (t : TypedTerm Γ a) : M String := do
  let g ← gammaName Γ
  let tn ← tyName a
  let value ← match t with
  | .bound v => pure (stringApp ".bound" [(renderVar v).1])
  | .zero => pure ".zero"
  | .one => pure ".one"
  | .boolean b => pure (stringApp ".boolean" [toString b])
  | .neg t => do pure (stringApp ".neg" [← termName Γ .scalar t])
  | .add s t => do pure (stringApp ".add" [← termName Γ .scalar s,← termName Γ .scalar t])
  | .mul s t => do pure (stringApp ".mul" [← termName Γ .scalar s,← termName Γ .scalar t])
  | .inv t => do pure (stringApp ".inv" [← termName Γ .scalar t])
  | .star t => do pure (stringApp ".star" [← termName Γ .scalar t])
  | .pair (a := a) (b := b) s t => do
      pure (stringApp ".pair" [← termName Γ a s,← termName Γ b t])
  | .fst (a := a) (b := b) t => do
      pure (stringApp ".fst" [← termName Γ (.prod a b) t])
  | .snd (a := a) (b := b) t => do
      pure (stringApp ".snd" [← termName Γ (.prod a b) t])
  | .lam (a := a) (b := b) t => do
      pure (stringApp ".lam" [← termName (a :: Γ) b t])
  | .app (a := a) (b := b) f t => do
      pure (stringApp ".app" [← termName Γ (.arrow a b) f,← termName Γ a t])
  | .nil => pure ".nil"
  | .cons (a := a) t ts => do
      pure (stringApp ".cons" [← termName Γ a t,← termName Γ (.list a) ts])
  | .map (a := a) (b := b) xs body => do
      pure (stringApp ".map" [← termName Γ (.list a) xs,← termName (a :: Γ) b body])
  | .sum (a := a) xs body => do
      pure (stringApp ".sum" [← termName Γ (.list a) xs,← termName (a :: Γ) .scalar body])
  | .ite (a := a) c s t => do
      pure (stringApp ".ite" [← termName Γ .boolean c,← termName Γ a s,← termName Γ a t])
  data ("TypedTerm " ++ g ++ " " ++ tn) value

partial def formulaName (Γ : List Ty) (p : TypedFormula Γ) : M String := do
  let g ← gammaName Γ
  let value ← match p with
  | .truth => pure ".truth"
  | .falsity => pure ".falsity"
  | .eq (a := a) s t => do
      pure (stringApp ".eq" [← termName Γ a s,← termName Γ a t])
  | .conj p q => do
      pure (stringApp ".conj" [← formulaName Γ p,← formulaName Γ q])
  | .imp p q => do
      pure (stringApp ".imp" [← formulaName Γ p,← formulaName Γ q])
  | .all a p => do
      pure (stringApp ".all" [← tyName a,← formulaName (a :: Γ) p])
  | .ex a p => do
      pure (stringApp ".ex" [← tyName a,← formulaName (a :: Γ) p])
  data ("TypedFormula " ++ g) value

