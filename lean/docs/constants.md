# Order of the constants

[Lean formalization](../README.md) · [Design](design.md)

One order for the whole proof. A constant may depend on everything which is chosen before it.

| Stage | Choose | Must not depend on |
|---|---|---|
| 0 | φ, μ | γ |
| 1 | a compact interval I in (0, 1), then the constants of Sections 4 and 6 up to Proposition 6.1 (i), uniformly for γ in I | γ in I, scales, positions, numbers of terms |
| 2 | γ; the numbers α, D, F, z and σ = γ − max(F, 0). From here on γ is fixed | |
| 3 | b₀ and the constants of Sections 5, 7 and 8; c₁ of Proposition 3.2 (iv); C of Proposition 3.3 | ν, r, the squares, the heights, the realization |
| 4 | the five numbers of Section 10 in this order: ζ, M₀, ρ₀, λ, M₁; then δ before κ; then c₂, κ₂, M₃, r₁ | ω, the rectangle, the heights, a |
| 5 | Section 11: C₁, then η, K, M, then δ(K, M), then τ; the limit n → ∞ comes before τ → 0 | ν, the cell, n |
| 6 | Theorem B. From here on constants may depend on it | ν |
| 7 | Section 12: the family (C_q), then N, ε, then C; in Proposition 12.10 (ii) κ before q | ν, H, R, t, x, ψ |
| 8 | Section 13 in normalized units: δ, ξ, N, C₀, then β and ξ of the barrier, then its C and r₀, then r₁ | ν, r, the squares, x, t |
| 9 | ν (only for Theorem C and Proposition 3.7 (ii) to (iv)), then ε | t, T, ρ, y |
| 10 | the realization, then random constants and thresholds | heights, squares, starting points |

In Theorem D and Proposition 3.7 (i), ν and t come after all constants.

## Points which decide the form of the statements

1. **Uniformity in γ** is needed only for the continuity of α. The statements of Sections 4 and 6 before Proposition 6.1 (i) are uniform for γ in a compact interval, which may be a single point.
2. **α is not a definition.** It is quantified over, with the property that it is the exponent of the crossing probabilities.
3. **Proposition 3.3 is about one explicit pair** (V, q) in all its parts. The event 𝓡′ and the number r₀ come before r and ν.
4. **The expected cost of this pair** is bounded through a measurable upper bound of the cost.
5. **Counts of squares "which meet a connected set"** count the squares for which some such set exists. The set may depend on the square.
6. **Lemma 6.6** is stated for a Borel set in the product of the spaces. Its constants come before the set, the function g and the spaces.
7. **"Good cells"** (Section 11.4) have the constant C₁ of Lemma 11.4 as an argument, and the five numbers of Section 10 are arguments of the lemmas which follow their choice. Nothing is chosen inside a definition.
8. **Hypotheses which the text states once for a whole section** are written out in each statement: the convention on ψ in Section 10, that c is bounded in Sections 12.3 and 12.4, and that "for all small r" in Section 13 means a threshold which does not depend on ν.
9. **Proposition 12.4** is stated for every continuous stream function with |ψ(x)| ≤ M(1 + |x|)^β for some M and some β < 1. That almost every stream function belongs to this class is a statement of its own.
10. **Proposition 3.5** has the hypothesis that it is not true that almost surely there is no carried function.
11. **Proposition 3.7 (iii):** κ comes before the stream function.
12. **Two forms of measurability.** See [Design](design.md).
