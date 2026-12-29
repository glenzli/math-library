# Certified adaptive Simpson bisection

[Chapter 19](../../../../../../books/numerical-analysis/19_certified_adaptive_simpson_and_error_indicators.md), Proposition 19.2 and Exercise 19.3.

The executable depth-bounded bisection applies the original local acceptance inequality before every split and evaluates each accepted leaf by the fine Simpson value. A uniform derivative bound provides a sufficient finite depth. The partition proof preserves adjacency and total length, and the true integral error is at most the absolute tolerance.

The exact source stopping inequality first succeeds at uniform depth three. The traversal returns exactly the eight dyadic leaves. The distinct physical nodes form the grid of step 1/32 with 33 points; the coarser sample sets embed into that grid.
