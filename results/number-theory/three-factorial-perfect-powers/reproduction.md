
# Supplementary reproducibility details

## solution.md

```sh
c++ -O3 -std=c++17 band.cpp -o band
./band > band.tsv
c++ -O3 -std=c++17 finite.cpp -o finite
./finite > finite.tsv
c++ -O3 -std=c++17 verify.cpp -lgmpxx -lgmp -o verify
./verify > replay.log
python3 check_roots.py
```



Requires C++17, GMP, and Python 3. The shift recheck runs up to \(10^8\) and can take several minutes. The first two steps reproduce the close range, and the final step checks the exact roots in both branches.

c++ -O3 -std=c++17 band.cpp -o band

c++ -O3 -std=c++17 finite.cpp -o finite

c++ -O3 -std=c++17 verify.cpp -lgmpxx -lgmp -o verify

python3 check_roots.py
