# Lean formalization of Note 1454

Lean 4.33.1 with Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.

Build order: Bracket, Kernel, Iterate, Boot, Tree, Select, Regeneration, BirthBounds, Renewal, Mixing, Lower, LogLimit, Minimum, Saturation, Main.

See Main.lean for the statements and the Verification section of the note for their scope.

The theorem `HJ.protection_exponent` takes four groups of explicit inputs: `BirthFacts`, `SourceMix`, `SatTimeLaw`, and `RenewalInput`. These encode the cited probability laws and renewal results, not the limiting exponent. The interpretation of the stopped probability as the limiting empirical fraction relies on the cited fringe-tree theorem.

To replay from this directory in the pinned Mathlib environment, with Lean and its dependencies on the search path:

```sh
export LEAN_PATH=".:$LEAN_PATH"
for m in Bracket Kernel Iterate Boot Tree Select Regeneration BirthBounds Renewal Mixing Lower LogLimit Minimum Saturation Main; do
  lean -o "$m.olean" "$m.lean" || exit 1
done
```
