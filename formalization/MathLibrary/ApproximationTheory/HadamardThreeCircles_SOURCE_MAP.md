# Approximation theory — Ch.66 three circles exact source map

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Two exact groups: §66.1 and paired exercise1. Actual circle max, complex annular maximum principle with integer power and rational-density approximation, equalized log bounds and zero cases. No nonvanishing assumption on f. Other Ch66 §66.2/3/4 and ex2–5 not counted. Frozen Leja aM definition reused; generalization covers all positive radii instead of original R>1 range. No shared entry change.

- 5–32 theorem h-a80384eefd93b94c: 真实球面最大模 aM 对所有 0<r<s<R 满足 M(s)≤M(r)^θ M(R)^{1−θ}，θ=log(R/s)/log(R/r)∈(0,1)；若闭外盘有非零值，则每个正半径 t≤R 最大模严格为正。 真实 compact sphere 极值定义扩展到任意正半径，闭盘最大模原理；配答1用真实整数幂全纯环域函数及有理稠密得到正边界界。对端点界允许零用 A+δ,B+δ 和实际连续幂右极限，不附加非零假设。若某正半径最大模为零，三圆与最大模推出整个内盘零，连续性延拓到闭盘，故非零函数最大模正。
- 123–127 exercise h-ccf00351660bed16: 真实环域上的全纯 F(z)=f(z)^b z^(−a)（a∈ℤ,b>0），实际最大模乘权不等式；有理 a/b 的对数权重不等式经 Rat.denseRange_cast 的闭性极限扩展全部实指数；等化两端得严格三圆不等式。 实际闭环域去掉的是 z=0（r>0），而非 f 的零点。普通整数 zpow 可微及复最大模原理，边界严格属于两个圆；对正点取实对数用 log_pow/log_zpow，不取复 log f。实际有理稠密及连续线性 max 不等式的闭包得到任意实指数，再代 λ 等化、整理 log 及 exp，零情况由主定理连续性处理。
