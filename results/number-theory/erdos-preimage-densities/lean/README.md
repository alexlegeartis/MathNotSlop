# Lean proof of Erdős’s preimage-density theorem

The main declaration is [`ErdosMultiplicity.original_density_and_all_positive`](PositiveDensityFinal.lean). It gives natural densities for the actual fibres of $n\mapsto n+\prod_{p\mid n}v_p(n)$ for every multiplicity $k\ge0$, proves each density strictly positive, gives total mass and first moment equal to one, and proves $\beta_0\ge1/16$.

The proof passes through finite periodic divisor profiles and an exact conditional sieve on residue classes. The headline theorem has no external mathematical hypotheses. Its kernel axioms are `propext`, `Classical.choice`, and `Quot.sound`.

## Replay

Use Lean 4.33.1 with Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` built or cached. Let `source` be the absolute path to this directory. From the pinned Mathlib checkout:

```sh
export LEAN_PATH="$source"
while IFS= read -r m; do
    lake env lean -j1 --root="$source" -o "$source/${m%.lean}.olean" "$source/$m" || exit
done < "$source/build-order.txt"
```
