# #h-f0ebc14bc8dc2fe5 多项式半范数向闭圆盘谱延拓

习题 #h-150289103e276e48（多项式半范数向闭圆盘谱延拓）：**1.5**　设 $\beta$ 是 $K[T]$ 上扩张 $K$ 的绝对值的实值乘法半范数，满足强三角不等式，且对所有 $P\in K[T]$ 有 $\beta(P)\le C\|P\|_{\mathrm G}$，其中 $C>0$ 固定。证明 $\beta$ 唯一延拓成 $\mathcal M(A)$ 的点。再证明仅用多项式的取值函数 $x\mapsto|P|_x$，就能生成 $\mathcal M(A)$ 的点态拓扑。

解答 #h-9613545941de1c03（对应 @h-150289103e276e48）：**1.5**　对任意多项式 $P$，由 $\beta(P)^m=\beta(P^m)\le C\|P\|_{\mathrm G}^m$ 开 $m$ 次方并取极限，得 $\beta(P)\le\|P\|_{\mathrm G}$。强三角不等式及 $\beta(-1)=1$ 给出
$$
|\beta(P)-\beta(Q)|\le\beta(P-Q)\le\|P-Q\|_{\mathrm G}.
$$
所以任何逼近 $f\in A$ 的多项式列 $(P_m)$ 都给出实 Cauchy 列 $(\beta(P_m))$，且其极限独立于逼近列。定义 $|f|_x=\lim_m\beta(P_m)$，则 $0\le |f|_x\le\|f\|_{\mathrm G}$，并在多项式上给出 $\beta$。

若 $P_m\to f$、$Q_m\to g$，则 $P_m+Q_m\to f+g$，第 1.3 节的乘积估计还给出 $P_mQ_m\to fg$。分别将多项式上的强三角不等式和乘法等式取极限，得 $|f+g|_x\le\max(|f|_x,|g|_x)$ 以及 $|fg|_x=|f|_x|g|_x$。常数作为多项式保持原绝对值，故 $x\in\mathcal M(A)$。任何这样的延拓都满足第 1.3 节的估计 $\bigl|\,|f|_x-|P_m|_x\,\bigr|\le\|f-P_m\|_{\mathrm G}$，所以只能取上述极限。

最后，取使所有 $x\mapsto|P|_x$ 连续的最粗拓扑，其中 $P\in K[T]$。在这个拓扑下，对任意 $f\in A$ 及其逼近多项式列，以上同一估计给出 $x\mapsto|P_m|_x$ 一致收敛于 $x\mapsto |f|_x$，因为上界与 $x$ 无关。因此后者也连续。这个拓扑既使全部元素的取值函数连续，又由其中一部分生成，故与点态拓扑相等。
