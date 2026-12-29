# #h-0ea40f25165652b9 Bernstein 多项式与定量一致逼近

本页登记《逼近论》第一章冻结对象。配套索引记录原章与题解确切位置。权重、端点和一致收敛的标准声明直接复用 Mathlib。

命题 #h-c29d414bebe6e433（两个中心矩）：对每个正整数 $n$ 和 $x\in[0,1]$，Bernstein 权重的中心一次矩为零，中心二次矩为 $x(1-x)/n$。
$$
\sum_{k=0}^n (k/n-x)p_{n,k}(x)=0,\qquad
\sum_{k=0}^n (k/n-x)^2p_{n,k}(x)=\frac{x(1-x)}{n}.
$$

命题 #h-fdd2e963b175d37d（一次函数与平方函数）：对每个正整数 $n$，$B_n(t\mapsto t)(x)=x$、$B_n(t\mapsto t^2)(x)=x^2+x(1-x)/n$。平方误差在中点达到一致范数 $1/(4n)$；$n=1$ 时是端点连线，$n\ge2$ 时严格大于平方函数的所有内部网格读数，特别是 $(B_2(t\mapsto t^2))(1/2)=3/8$。

引理 #h-6ab50ac29e9e2dc1（远处样点的权重）：对每个正整数 $n$、$x\in[0,1]$ 和 $\delta>0$，
$$
\sum_{|k/n-x|\ge\delta}p_{n,k}(x)\le\frac{x(1-x)}{n\delta^2}\le\frac1{4n\delta^2}.
$$

定理 #h-e204c364373e4bc0（实际有界次数多项式与一致收敛）：对任意 $f\in C([0,1])$，由 Bernstein 样点公式构成的真实 $\mathbb R[X]$ 多项式 $P_n$ 次数至多为 $n$，其在单位闭区间的限制是一致范数趋于 $f$ 的 $B_nf$。

习题 #h-f929414ee86fed39（样点最大误差、最优常数与保序）：若 $D=\max_{0\le k\le n}|f(k/n)-g(k/n)|$，则 $\|B_nf-B_ng\|_\infty\le D\le\|f-g\|_\infty$。第一个不等式中的系数 $1$ 最优；若所有样点有 $f(k/n)\le g(k/n)$，则全区间有 $B_nf\le B_ng$。

解答 #h-bab2a5cc67fd097a（对应 @h-f929414ee86fed39）：差值是样点差的非负加权平均，故由三角不等式得上界，由权重非负得保序。取 $f\equiv1$、$g\equiv0$ 取等号。

习题 #h-3d4539e73a140ce6（Lipschitz 一致逼近速率）：若 $L\ge0$ 且 $|f(s)-f(t)|\le L|s-t|$ 对全区间任意两点成立，则每个正整数 $n$ 都有 $\|B_nf-f\|_\infty\le L/(2\sqrt n)$。

解答 #h-d9cb2e0ea5818de0（对应 @h-3d4539e73a140ce6）：记 $d_k=|k/n-x|$、$p_k=p_{n,k}(x)$，则点态误差至多是 $L\sum_k d_kp_k$。有限加权 Cauchy–Schwarz、权重和为一及中心二次矩给出 $\sum_k d_kp_k\le\sqrt{x(1-x)/n}\le1/(2\sqrt n)$。同一估计用于所有 $x$，也涵盖 $L=0$。
