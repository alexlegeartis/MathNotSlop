# Square checks for Erdős #1108: 1+m!+n!

Run the four checks separately, in any order, with Node.js:

    node square1m.js
    node square10m.js
    node square100m.js
    node fixed-square-shifts.js

The supplied logs are complete output. The default bounds of the first three programs are disjoint and cover every smaller index from 2 through 100,000,000 other than 4, 5 and 7. The fixed-shift program checks those three through n = 10^8; the analytic citation in the proof excludes larger n at those fixed shifts. The 100 million check uses up to a few hundred MB of memory.
