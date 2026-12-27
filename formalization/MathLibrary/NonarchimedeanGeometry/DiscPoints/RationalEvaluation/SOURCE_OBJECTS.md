# #h-5cbfed3d246a583c 闭圆盘有理点评价与拓扑

习题 #h-5160c700cfc3394d（闭圆盘有理点评价与拓扑）：**1.3**　设 $x\in\mathcal M(A)$、$a\in K$，且 $|T-a|_x=0$。证明 $|a|\le 1$ 且 $x=x_a$。进一步证明 $t\mapsto x_t$ 将 $K$ 的闭单位圆盘拓扑嵌入 $\mathcal M(A)$。可先用 $t^n-s^n$ 的因式分解来估计 $|f(t)-f(s)|$。

解答 #h-9ade9d1c838e2f53（对应 @h-5160c700cfc3394d）：**1.3**　若 $|f-g|_x=0$，则由半范数的强三角不等式及 $|-1|_x=1$ 得 $|f|_x=|g|_x$。取 $f=T$、$g=a$，可知 $|a|=|T|_x\le 1$。对任意多项式 $P$，在 $K[T]$ 中可写 $P(T)-P(a)=(T-a)Q(T)$，所以 $|P-P(a)|_x=0$，即 $|P|_x=|P(a)|$。再取 $f\in A$ 的截断多项式 $P_m$。由
$$
\bigl|\,|f|_x-|P_m|_x\,\bigr|\le\|f-P_m\|_{\mathrm G}
\quad\text{与}\quad
|f(a)-P_m(a)|\le\|f-P_m\|_{\mathrm G}
$$
得到 $|f|_x=|f(a)|$，故 $x=x_a$。

设 $|t|,|s|\le 1$。对 $n\ge 1$，恒等式
$$
t^n-s^n=(t-s)\sum_{j=0}^{n-1}t^{n-1-j}s^j
$$
及强三角不等式给出 $|t^n-s^n|\le |t-s|$。对截断多项式应用此估计，常数项相消，再取极限，得 $|f(t)-f(s)|\le \|f\|_{\mathrm G}|t-s|$。因而对每个 $f\in A$，$t\mapsto |f(t)|$ 连续，$t\mapsto x_t$ 在点态拓扑下连续。

若 $s\ne t$，函数 $T-s$ 在 $x_s$、$x_t$ 的值分别为 $0$ 与 $|t-s|$，所以该映射单射。对每个 $|s|\le 1$、$\delta>0$，闭单位圆盘内的开球条件 $|t-s|<\delta$ 对应到像内的开集条件 $|T-s|_{x_t}<\delta$。这给出像到 $K$ 的闭单位圆盘的逆映射的连续性。
