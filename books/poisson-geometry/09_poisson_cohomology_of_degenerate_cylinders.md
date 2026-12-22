# 第九章　幂次退化圆柱的 Poisson 上同调

在 $x=0$ 的两侧，$x^m\,\partial_x\wedge\partial_\theta$ 都是非退化的。但要判断一个向量场能否由**一个光滑且周期的函数**生成，不能只在两侧算原函数：有些系数在 $x=0$ 无法消去，还有一项即使光滑跨过这条线，也绕不过圆周的周期。

令 $I=(-1,1)$、$S^1=\mathbb R/(2\pi\mathbb Z)$，$\partial_\theta$ 表示角方向的全局单位坐标场；角度 $\theta$ 本身只在局部或覆盖直线上使用。固定整数 $m\ge1$，在 $I\times S^1$ 上取
$$
\pi_m=x^m\,\partial_x\wedge\partial_\theta .
$$
任何二维双向量给出的括号都满足 Jacobi，因为 Jacobiator 为交错三导子，二维上只能为零。所有函数和向量场均在整张圆柱上光滑，不要求紧支撑。

## 9.1　把复形写成两个微分算子

在二维上，可取如下符号来计算 Poisson 上同调：
$$
C^\infty(I\times S^1)\xrightarrow{\,f\mapsto X_f\,}
\mathfrak X(I\times S^1)\xrightarrow{\,X\mapsto\mathcal L_X\pi_m\,}
\Gamma(\wedge^2T(I\times S^1))\longrightarrow0.
$$
第二箭头若取相反符号，核与像不变。Jacobi 恒等式说明 Hamilton 场保持括号，故这两箭头的复合为零。记三处的上同调为 $H^0,H^1,H^2$。特别地，$H^1$ 正是第八章中的「Poisson 向量场模 Hamilton 向量场」。

写 $X=a\partial_x+b\partial_\theta$，其中 $a,b$ 是光滑周期函数。按本书的 Hamilton 符号，
$$
X_f=-x^m f_\theta\partial_x+x^m f_x\partial_\theta,\qquad
\mathcal L_X\pi_m
=x^{m-1}(ma-x a_x-x b_\theta)\,\partial_x\wedge\partial_\theta .
\tag{9.1}
$$
第二式由 $X(x^m)=mx^{m-1}a$ 和 $[X,\partial_x]=-a_x\partial_x-b_x\partial_\theta$、$[X,\partial_\theta]=-a_\theta\partial_x-b_\theta\partial_\theta$ 逐项得出。若 $X_f=0$，两个偏导在 $x\ne0$ 处都为零，所以 $f$ 在两侧分别为常数；连续性迫使这两个常数相同。因此 $H^0=\mathbb R$。秩为零的一整条圆周上虽然每点都是一张叶，整体 Casimir 并不能单独区分它们。

以下把 $u$ 在 $x=0$ 的第 $j$ 个 Taylor 系数记为
$$
u_j(\theta)=\frac{1}{j!}\,\partial_x^j u(0,\theta),\qquad j\ge0.
$$
这只用有限阶。有 $\displaystyle u=\sum_{j=0}^{r-1}u_jx^j+x^r U$，其中 $U$ 光滑周期：Taylor 积分余项可写成 $\frac{1}{(r-1)!}\int_0^1(1-s)^{r-1}\partial_x^r u(sx,\theta)\,ds$，各阶求导仍可在积分内完成。以 $\langle v\rangle=(2\pi)^{-1}\int_0^{2\pi}v(\theta)\,d\theta$ 表示圆周平均。这两种信息分别记录横向系数和周向周期。

## 9.2　一阶：低阶系数、临界阶常数与圆周平均

**定理 9.1（一阶 Poisson 上同调）。** 作为实向量空间，
$$
H^1(\pi_m)\cong \big(C^\infty(S^1)\big)^{\oplus(m-1)}\oplus\mathbb R^2.
\tag{9.2}
$$
前 $m-1$ 项可取 Poisson 向量场的 $b_0,\ldots,b_{m-2}$；后两项可取 $b_{m-1}$（它必为常数）与 $\langle a_m\rangle$。当 $m=1$ 时，前面的函数项为空。

**证明。** 向量场是 Poisson 的条件由 (9.1) 给出。除去 $x^{m-1}$ 后，等式先在 $x\ne0$ 处成立，再由光滑性延到整张圆柱：
$$
ma-xa_x=x b_\theta.
\tag{9.3}
$$
比较最初几阶，得 $a_0=0$，并对 $1\le j\le m$ 有 $(m-j)a_j=b'_{j-1}$。故 $b'_{m-1}=0$，而对 $j<m$，$a_j$ 已由 $b_{j-1}$ 决定。反过来，可对任意函数 $\beta$ 和 $0\le j\le m-2$ 写出 Poisson 场
$$
\frac{\beta'(\theta)}{m-j-1}x^{j+1}\partial_x+
\beta(\theta)x^j\partial_\theta ;
$$
代入 (9.3) 即可检验。常数方向 $c=b_{m-1}$ 由 $c\,x^{m-1}\partial_\theta$ 实现。这些系数也都不会被 Hamilton 场改动，因为后者的两分量均有因子 $x^m$。

减去这些代表后，剩余场的分量形如 $a=x^m A,\ b=x^m B$，且 (9.3) 等价于 $A_x+B_\theta=0$。对 $\theta$ 积分，知 $\langle A(x,\cdot)\rangle$ 与 $x$ 无关；记为 $\lambda=\langle a_m\rangle$。Hamilton 场要求 $A=-f_\theta$，故 $\lambda=0$ 是必要条件。反过来，减去 $\lambda x^m\partial_x$ 后可取
$$
f(x,\theta)=\int_0^x B(s,\theta)\,ds-
\int_0^\theta\bigl(A(0,u)-\lambda\bigr)\,du .
$$
第二个积分因被积函数的平均为零而周期，第一项也周期。求导给 $f_x=B$、$f_\theta=-A+\lambda$；由此正好恢复剩余向量场减去 $\lambda x^m\partial_x$。所以所列数据为零时原场为 Hamilton 场；每项又确有代表，证明 (9.2)。$\square$

当 $m=1$ 时，两条实方向可以取 $\partial_\theta$ 与 $x\partial_x$。前者无法跨过 $x=0$ 写成 Hamilton 场，后一条在角坐标图上可用 $f=-\theta$ 产生，但这个 $f$ 不能贴成圆柱上的周期函数。

## 9.3　二阶：不可能出现的低次项与一次共振

**定理 9.2（二阶 Poisson 上同调）。** 作为实向量空间，
$$
H^2(\pi_m)\cong \big(C^\infty(S^1)\big)^{\oplus(m-1)}\oplus\mathbb R .
\tag{9.4}
$$
对双向量 $k(x,\theta)\,\partial_x\wedge\partial_\theta$，对应的数据可取 $k_0,\ldots,k_{m-2}$ 以及 $\langle k_{2m-1}\rangle$。换句话说，该双向量是 $\mathcal L_X\pi_m$ 当且仅当这些数据全为零。

**证明。** 式 (9.1) 先给出因子 $x^{m-1}$，所以 $k_0,\ldots,k_{m-2}$ 必为零。把余下的 $k$ 写为 $x^{m-1}G$。此时 $G=ma-xa_x-xb_\theta$，其第 $m$ 次系数为 $-b'_{m-1}$：来自 $a_m$ 的两项恰相消。故 $\langle G_m\rangle=\langle k_{2m-1}\rangle=0$。

反过来，若低次系数都为零，Taylor 余项给出光滑的 $G$。写
$$
G=\sum_{j=0}^{m} G_j(\theta)x^j+x^{m+1}R(x,\theta).
$$
取 $\alpha$ 为 $G_m$ 的周期原函数（因平均为零），并定义
$$
a=\sum_{j=0}^{m-1}\frac{G_j(\theta)}{m-j}x^j-
x^m\int_0^x R(s,\theta)\,ds,\qquad
b=-x^{m-1}\alpha(\theta).
$$
前一和式经过 $ma-xa_x$ 给出 $j<m$ 的各项，后一积分在同一算子下给出 $x^{m+1}R$；$-x b_\theta$ 恰补 $x^mG_m$。故 $\mathcal L_X\pi_m$ 的系数正是 $k$。任给低次系数和一个实数 $\lambda$，用 $\sum_{j=0}^{m-2}k_j x^j+\lambda x^{2m-1}$ 实现相应的商数据。$\square$

**例 9.3（模类落在哪一项）。** 在圆柱上取均匀密度。式 (8.1) 直接给 $Z=-m x^{m-1}\partial_\theta$，所以按 (9.2) 它在实常数 $b_{m-1}$ 一项上的值是 $-m$，其余为零。它对每个 $m\ge1$ 都非零，包括在零秩圆周上取零的 $m\ge2$。这里障碍来自不能消去的横向低阶量，不是来自圆周平均 $\langle a_m\rangle$。

## 习题

[查看本章题解](SOLUTIONS.md#第九章)

<div data-mb-exercise="ch09-ex01">

**练习 9.1。** 令 $m=1$。对
$$
X=x(2-x\cos\theta)\partial_x+(3+x\sin\theta)\partial_\theta
$$
检验它是 Poisson 向量场，求其 $H^1$ 类，并显式写出被丢进 Hamilton 子空间的部分。

</div>

<div data-mb-exercise="ch09-ex02">

**练习 9.2。** 令 $m=2$。对任意光滑周期函数 $\beta$，取 $X=x\beta'(\theta)\partial_x+\beta(\theta)\partial_\theta+4x\partial_\theta$。检验它是 Poisson 场，求三项商数据，说明把 $\beta$ 换成别的函数是否可能仍得到同一个类。

</div>

<div data-mb-exercise="ch09-ex03">

**练习 9.3。** 令 $m=1$，$k=\cos\theta+x\sin\theta+x^2$。给出 $X$ 使 $\mathcal L_X\pi_1=k\,\partial_x\wedge\partial_\theta$。若把 $k$ 换成 $k+x$，还能做到吗？

</div>

<div data-mb-exercise="ch09-ex04">

**练习 9.4。** 令 $m=3$，$k=1+x\cos\theta+x^2\sin\theta+x^5(2+\cos\theta)$。求它的 $H^2$ 类，找一个只含三项的代表，并对原式与代表的差写出 $\mathcal L_X\pi_3$ 的原像 $X$。

</div>

<div data-mb-exercise="ch09-ex05">

**练习 9.5。** 若把圆周换成 $\mathbb R_\theta$，仍用 $\pi_m$，重新计算 $H^1,H^2$。指出哪些系数仍能阻止消除，哪些原有的障碍因角变量不再周期而消失。

</div>
