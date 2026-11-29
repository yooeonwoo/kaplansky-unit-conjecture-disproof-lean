/-
Copyright 2026 Eonwoo Yoo.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import KaplanskyUnit

@[expose] public section

namespace Kaplansky

lemma promislow_group_is_torsionfree :
    Monoid.IsTorsionFree PromislowGroup :=
  Promislow.torsionFree

theorem UnitConjecture.counterexamples.i (p : ℕ) [hp : Fact p.Prime] :
    ∃ (u : (MonoidAlgebra (ZMod p) PromislowGroup)ˣ), ¬IsTrivialUnit u.val :=
  Murray.prime_unit p

theorem UnitConjecture.counterexamples.ii :
    ∃ (u : (MonoidAlgebra ℂ PromislowGroup)ˣ), ¬IsTrivialUnit u.val :=
  Gardam.complex_unit

theorem counter_unit_conjecture :
    ∃ (G : Type) (_ : Group G) (_ : Monoid.IsTorsionFree G),
    ∀ (p : ℕ) (_ : p = 0 ∨ p.Prime),
    ∃ (K : Type) (_ : Field K) (_ : CharP K p) (u : (MonoidAlgebra K G)ˣ), ¬IsTrivialUnit u.val :=
  ⟨PromislowGroup, _, Promislow.torsionFree, fun p hp =>
    hp.by_cases (by rintro rfl; exact ⟨ℂ, _, inferInstance, Gardam.complex_unit⟩)
      fun h => have := Fact.mk h; ⟨ZMod p, _, inferInstance, Murray.prime_unit p⟩⟩

theorem counter_unit_conjecture_weak (p : ℕ) (hp : p = 0 ∨ p.Prime) :
    ∃ (G : Type) (_ : Group G) (_ : Monoid.IsTorsionFree G)
      (K : Type) (_ : Field K) (_ : CharP K p) (u : (MonoidAlgebra K G)ˣ), ¬IsTrivialUnit u.val :=
  have ⟨G, _, _, hG⟩ := counter_unit_conjecture
  ⟨G, _, ‹_›, hG p hp⟩

end Kaplansky
