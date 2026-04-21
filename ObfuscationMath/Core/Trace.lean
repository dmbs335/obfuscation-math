namespace ObfuscationMath.Core.Trace

abbrev Trace (alpha : Type) := List alpha

def IsPrefix {alpha : Type} (xs ys : Trace alpha) : Prop :=
  Exists fun suffix => ys = xs ++ suffix

theorem prefix_nil {alpha : Type} (xs : Trace alpha) : IsPrefix [] xs := by
  exact ⟨xs, by simp [IsPrefix]⟩

theorem prefix_refl {alpha : Type} (xs : Trace alpha) : IsPrefix xs xs := by
  exact ⟨[], by simp [IsPrefix]⟩

theorem prefix_append_right {alpha : Type} (xs suffix : Trace alpha) :
    IsPrefix xs (xs ++ suffix) := by
  exact ⟨suffix, rfl⟩

theorem prefix_trans {alpha : Type} {xs ys zs : Trace alpha} :
    IsPrefix xs ys -> IsPrefix ys zs -> IsPrefix xs zs := by
  intro hxy hyz
  rcases hxy with ⟨suffix1, h1⟩
  rcases hyz with ⟨suffix2, h2⟩
  subst h1
  subst h2
  exact ⟨suffix1 ++ suffix2, by simp [List.append_assoc]⟩

end ObfuscationMath.Core.Trace
