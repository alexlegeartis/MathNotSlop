# Proof

Greedy decreasing-index selection gives the reverse center. After burning a prescribed center first, the residual parking functions are counted by the directed matrix-tree determinant with diagonal n−1−tⱼ, where tⱼ is the number of center indices larger than j. Multiply by k! for the center choices and sum over residual subsets.

Redistribute downward rows in descending order. Group the residual subsets by their suffix above the modified row. The still-complete prefix block is diagonal minus an all-ones matrix. Its Schur complement expresses the change of each group as a common scalar times a weighted sum of the moved multiplicities. Adjacent prefix targets have equal weights: subsets containing both adjacent targets have the same factors for either omission, and subsets containing one are paired by swapping membership without changing the rank of the other elements. The weights are thus constant and the total multiplicity change is zero. Invariance follows; the authors' endpoint formula gives the common count.

The PDF gives the exact determinant calculation and source scope.
