# Dyadic infinite product (Exercise 16.2)

Original question lines 116–120, original paired answer lines 1204–1212 at revision `62d4a8d36c3a80ee4cd777b3bcf6d0e2c4514d3a`, exact current bytes.

- `dyadicProduct`, `dyadicProduct_mul`: actual product over range N, hence the paired answer's product through index N is the code at N+1; finite telescoping follows by induction using (1-w)(1+w)=1-w².
- `dyadicProduct_error_bound`: precise closed-disk estimate r^(2^N)/(1-r), using the genuine telescoping identity and reverse triangle inequality.
- `dyadicProduct_limit`: convergence on each compact subset of the unit disk via real compact norm maximum, exponent 2^N≥N, and real geometric powers. Hence actual locally uniform convergence as in the paired answer, not merely pointwise.
- `dyadicProduct_holomorphic_extension`: explicit rational function is holomorphic throughout the punctured plane, and therefore extends the computed product limit.
- `dyadicProduct_no_entire_extension`: an entire extension would make (1-z)F(z)=1 near zero; the analytic identity theorem forces it everywhere, impossible at 1.
- `dyadicProduct_simple_pole`: on the actual punctured plane, (z-1)/(1-z)=-1, explicitly witnessing the simple pole.

Strict pinned selected target 2666/2666, 10 independent standard-axiom declarations including 7 local declarations.
