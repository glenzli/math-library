# #h-5cf223e9cc693445 非负矩阵的谱半径与正权重

教材来源为 Git 修订 `f331e06b22aa42968b40e2481e263607a0af5cb3` 的 `books/linear-algebra/198_generalized_diagonal_dominance_and_inverse_bounds.md` 第 23–38 行。

定理 #h-bc5dd0faa6d68471（非负矩阵的谱半径与正权重）。设 $B$ 为逐项非负实方阵，以同一个矩阵的复化定义 $\rho(B)$。存在逐项正的 $w$ 使 $Bw<w$，当且仅当 $\rho(B)<1$。在非空行集上，还有
$$
\rho(B)=\inf_{w_i>0}\max_i\frac{(Bw)_i}{w_i}.
$$

**证明。** 对正向量 $w$，令 $W=\operatorname{diag}(w_i)$。$W^{-1}BW$ 与 $B$ 的复化同谱，且逐项非负。它的无穷算子范数等于最大行和，即 $\max_i(Bw)_i/w_i$。故谱半径不超过每个正权重的最大比值。若 $Bw<w$，有限最大值严格小于一。

给定 $t>\rho(B)$，令 $D=B/t$。由 Gelfand 公式，可取正整数 $m$ 使 $\|D^m\|_\infty<1$。令 $w=(I+D+\cdots+D^{m-1})\mathbf1$。逐项非负性给出 $w\ge\mathbf1$，而有限几何和恒等式给出 $Dw=w-\mathbf1+D^m\mathbf1<w$，因为 $D^m$ 每个行和都小于一。因此 $Bw<t w$。取 $t=1$ 得正权重判据的反方向。对下确界，权重域非空，每个比值的最大值下界均为谱半径，且每个 $t>\rho(B)$ 都有一个正权重的最大比值严格低于 $t$。两边合起来得到所求等式。
