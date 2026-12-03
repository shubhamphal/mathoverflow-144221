module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Metrizable.Basic


@[expose] public section

namespace Mathoverflow144221

/-- A function `d` is a metric on `X`. -/
def IsMetric {X : Type} (d : X → X → ℝ) : Prop :=
  (∀ x, d x x = 0) ∧
  (∀ x y, d x y = 0 → x = y) ∧
  (∀ x y, d x y = d y x) ∧
  (∀ x y z, d x z ≤ d x y + d y z)

/-- The metric `d` induces the given topology on `X`. -/
def InducesTopology {X : Type} [TopologicalSpace X] (d : X → X → ℝ) : Prop :=
  ∀ s : Set X, IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, {y | d x y < ε} ⊆ s

/-- Infimal `h`-cost of a finite cover of `X` by open `d`-balls of radius less than `ε`. -/
noncomputable def coveringEnergy {X : Type} (d : X → X → ℝ) (h : ℝ → ℝ) (ε : ℝ) :
    ENNReal :=
  sInf { ∑ p ∈ s, ENNReal.ofReal (h p.2) |
    (s : Finset (X × ℝ))
    (_ : ∀ p ∈ s, 0 ≤ p.2 ∧ p.2 < ε)
    (_ : ∀ x : X, ∃ p ∈ s, d x p.1 < p.2) }

/-- The covering energy `L(d, h)`, obtained as the monotone limit of
`coveringEnergy` as the radius bound tends to zero. -/
noncomputable def L {X : Type} (d : X → X → ℝ) (h : ℝ → ℝ) : ENNReal :=
  ⨆ n : ℕ, coveringEnergy d h ((n + 1 : ℝ)⁻¹)


theorem exists_peano_spaces_same_coveringEnergy_no_homeomorphic_opens :
    ∃ (X Y : Type) (tX : TopologicalSpace X) (tY : TopologicalSpace Y),
      @CompactSpace X tX ∧ @ConnectedSpace X tX ∧ @LocallyConnectedSpace X tX ∧
      @TopologicalSpace.MetrizableSpace X tX ∧
      @CompactSpace Y tY ∧ @ConnectedSpace Y tY ∧ @LocallyConnectedSpace Y tY ∧
      @TopologicalSpace.MetrizableSpace Y tY ∧
      (∀ (d : X → X → ℝ), IsMetric d → @InducesTopology X tX d →
        ∃ (d' : Y → Y → ℝ), IsMetric d' ∧ @InducesTopology Y tY d' ∧
          (∃ (f : X → Y) (r : Y → X),
            @Continuous X Y tX tY f ∧ @Continuous Y X tY tX r ∧
            (∀ x : X, r (f x) = x) ∧
            (∀ x₁ x₂ : X, d' (f x₁) (f x₂) = d x₁ x₂) ∧
            (∀ y₁ y₂ : Y, d (r y₁) (r y₂) ≤ d' y₁ y₂)) ∧
          ∀ (h : ℝ → ℝ), L d h = L d' h) ∧
      (∀ (d : Y → Y → ℝ), IsMetric d → @InducesTopology Y tY d →
        ∃ (d' : X → X → ℝ), IsMetric d' ∧ @InducesTopology X tX d' ∧
          (∃ (f : Y → X) (r : X → Y),
            @Continuous Y X tY tX f ∧ @Continuous X Y tX tY r ∧
            (∀ y : Y, r (f y) = y) ∧
            (∀ y₁ y₂ : Y, d' (f y₁) (f y₂) = d y₁ y₂) ∧
            (∀ x₁ x₂ : X, d (r x₁) (r x₂) ≤ d' x₁ x₂)) ∧
          ∀ (h : ℝ → ℝ), L d h = L d' h) ∧
      ¬ ∃ (U : Set X) (V : Set Y),
        @IsOpen X tX U ∧ @IsOpen Y tY V ∧ U.Nonempty ∧ V.Nonempty ∧
          Nonempty (@Homeomorph U V (@instTopologicalSpaceSubtype X (· ∈ U) tX)
            (@instTopologicalSpaceSubtype Y (· ∈ V) tY)) :=
  sorry

theorem mathoverflow_144221 :
    ¬ (∀ (X Y : Type)
      [TopologicalSpace X] [CompactSpace X] [ConnectedSpace X]
      [LocallyConnectedSpace X] [TopologicalSpace.MetrizableSpace X]
      [TopologicalSpace Y] [CompactSpace Y] [ConnectedSpace Y]
      [LocallyConnectedSpace Y] [TopologicalSpace.MetrizableSpace Y],
      (∀ (d : X → X → ℝ), IsMetric d → InducesTopology d →
        ∃ (d' : Y → Y → ℝ), IsMetric d' ∧ InducesTopology d' ∧
          ∀ (h : ℝ → ℝ), Continuous h → Monotone h → h 0 = 0 →
            (∀ t, 0 ≤ h t) → L d h = L d' h) →
      (∀ (d : Y → Y → ℝ), IsMetric d → InducesTopology d →
        ∃ (d' : X → X → ℝ), IsMetric d' ∧ InducesTopology d' ∧
          ∀ (h : ℝ → ℝ), Continuous h → Monotone h → h 0 = 0 →
            (∀ t, 0 ≤ h t) → L d h = L d' h) →
      ∃ (U : Set X) (V : Set Y),
        IsOpen U ∧ IsOpen V ∧ U.Nonempty ∧ V.Nonempty ∧
          Nonempty (U ≃ₜ V)) :=
  sorry

end Mathoverflow144221

end
