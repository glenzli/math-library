# 第三章　为什么要先看一步，再从原处更新

上一章逐次靠近解，靠的是强单调性提供的负项。若算子只把向量转过直角，它仍然单调，却不会让一次沿负方向的更新靠近原点：走出的新线段与原半径垂直，距离反而增加。一个可行的修正是先算出试探点，到那里重新读一次方向，然后从原来的点出发，用第二次读数更新。本章把这两次投影分别放进同一个内积估计，看看它们为何能控制后续误差。

## 3.1 单调够不够，先看一个能算尽的例子

本章沿用第二章的实 Hilbert 空间 $H$、非空闭凸集 $K$ 和变分不等式 $\operatorname{VI}(K,F)$。称 $F:K\to H$ **单调**，如果对所有 $x,y\in K$ 都有
$$
\langle F(x)-F(y),x-y\rangle\ge0.
$$
它与强单调的区别是，右端不再有一个正常数乘 $\|x-y\|^2$。

**例题 3.1（单步投影甚至会发散）。** 取 $K=\mathbb R^2$、$F(x)=Jx$，其中 $J(x_1,x_2)=(-x_2,x_1)$。因 $\langle Jd,d\rangle=0$ 且 $\|Jd\|=\|d\|$，$F$ 单调且是 $1$-Lipschitz，却不强单调。无约束变分不等式的解要求 $F(u)=0$：取 $v=u-F(u)$ 即见必要性，充分性显然。故唯一解为 $0$。单步投影在无约束时变成 $x^+=x-\tau Jx$，于是
$$
\|x^+\|^2=(1+\tau^2)\|x\|^2.
$$
无论正步长多小，只要非零初值，迭代都会离开解。

**定义 3.2（外梯度迭代）。** 给定 $x_0\in K$、$\tau>0$，每轮计算
$$
y_k=P_K(x_k-\tau F(x_k)),\qquad
x_{k+1}=P_K(x_k-\tau F(y_k)).
\tag{3.1}
$$
第二次仍从 $x_k$ 出发，不是从 $y_k$ 再走。两次用到的 $F$ 的自变量都在 $K$ 中。对例题 3.1，不需要投影，且 $J^2=-I$，所以
$$
y_k=(I-\tau J)x_k,\qquad
x_{k+1}=\bigl((1-\tau^2)I-\tau J\bigr)x_k.
$$
因此 $\|x_{k+1}\|^2=(1-\tau^2+\tau^4)\|x_k\|^2$，当 $0<\tau<1$ 时严格缩小。第二次读数带来了沿径向的 $-\tau^2x_k$，这在单步更新中不存在。

## 3.2 两次投影产生一个不等式

**引理 3.3（单步能量估计）。** 设 $F$ 为 $L$-Lipschitz，$L>0$，不必先假设它单调。在式 (3.1) 的一轮中写 $x=x_k$、$y=y_k$、$x^+=x_{k+1}$。对每个 $v\in K$，
$$
\begin{aligned}
2\tau\langle F(y),y-v\rangle
&\le \|x-v\|^2-\|x^+-v\|^2\\
&\quad-(1-\tau L)\bigl(\|x-y\|^2+\|y-x^+\|^2\bigr).
\end{aligned}
\tag{3.2}
$$

**证明。** 对第二次投影使用定理 2.2 的内积刻画，
$$
\tau\langle F(y),x^+-v\rangle\le\langle x-x^+,x^+-v\rangle.
$$
将右端写成平方距离之差，并在左端加上 $\tau\langle F(y),y-x^+\rangle$，得到
$$
2\tau\langle F(y),y-v\rangle\le
\|x-v\|^2-\|x^+-v\|^2-\|x-x^+\|^2+2\tau\langle F(y),y-x^+\rangle .
$$
接下来用第一次投影，在它的内积刻画里取比较点 $x^+\in K$，得
$$
\langle x-y,x^+-y\rangle\le\tau\langle F(x),x^+-y\rangle.
$$
展开上一个式子中的 $-\|x-x^+\|^2$，两项的交叉积是 $2\langle x-y,x^+-y\rangle$。因此上式最后两项之和至多为
$$
-\|x-y\|^2-\|y-x^+\|^2
+2\tau\langle F(x)-F(y),x^+-y\rangle.
$$
由 Lipschitz 界和 $2ab\le a^2+b^2$，第三项至多 $\tau L(\|x-y\|^2+\|y-x^+\|^2)$。整理得式 (3.2)。

**定理 3.4（相对于解的距离递减，有限维时迭代收敛）。** 设 $F$ 单调且 $L$-Lipschitz，$0<\tau<1/L$，并假设 $\operatorname{VI}(K,F)$ 有解。则对任意一个解 $u$，式 (3.1) 有
$$
\begin{aligned}
\|x_{k+1}-u\|^2
&\le\|x_k-u\|^2-(1-\tau L)\bigl(\|x_k-y_k\|^2+\|y_k-x_{k+1}\|^2\bigr),\\
\min_{0\le k<N}\|x_k-y_k\|^2
&\le \frac{\|x_0-u\|^2}{N(1-\tau L)}\quad(N\ge1).
\end{aligned}
$$
若 $H$ 有限维，$x_k$ 和 $y_k$ 都收敛到某个解；这里不保证解唯一。

**证明。** 由单调性和 $u$ 的变分不等式，$\langle F(y_k),y_k-u\rangle\ge\langle F(u),y_k-u\rangle\ge0$。在引理 3.3 中取 $v=u$，丢掉左侧的非负项得到第一个不等式。这表示对每一个解距离都不增，称为关于解集的 Fejér 单调性。求和并消去相邻平方距离，得
$$
(1-\tau L)\sum_{k=0}^{N-1}\bigl(\|x_k-y_k\|^2+\|y_k-x_{k+1}\|^2\bigr)
\le\|x_0-u\|^2.
$$
它同时给出最小步位移的界和 $\|x_k-y_k\|\to0$。

若 $H$ 有限维，由距离不增，$(x_k)$ 有界，故存在收敛子列 $x_{k_j}\to x_*\in K$，闭性保证极限可行。由 $\|x_k-y_k\|\to0$，$y_{k_j}$ 也趋于 $x_*$。用 $F$ 的连续性和推论 2.3 对投影的连续性，在式 (3.1) 的第一式取极限得 $x_*=P_K(x_*-\tau F(x_*))$。命题 2.6 说明 $x_*$ 是解。把第一个距离估计用在这个解上，$\|x_k-x_*\|$ 不增，且其一个子列趋于零，故整列趋于零；$y_k$ 有相同极限。本章不从无限维中的有界性推出范数收敛子列。

## 3.3 每一步未必好读，均值有一个间隙界

**命题 3.5（在比较点读算子：Minty 等价式）。** 设 $F$ 单调连续。对 $u\in K$，它解 $\operatorname{VI}(K,F)$ 当且仅当
$$
\langle F(v),v-u\rangle\ge0\quad\text{对每个 }v\in K .
\tag{3.3}
$$

**证明。** 若 $u$ 解式 (2.2)，按单调性，$\langle F(v),v-u\rangle\ge\langle F(u),v-u\rangle\ge0$。反过来，固定 $v\in K$，把比较点取为 $v_t=u+t(v-u)$，其中 $0<t\le1$。由凸性 $v_t\in K$，式 (3.3) 给出 $t\langle F(v_t),v-u\rangle\ge0$。除以 $t$ 并令 $t\downarrow0$，用连续性得到式 (2.2)。

**定义 3.6（在比较集上的间隙）。** 给定非空 $D\subset K$，对 $z\in K$ 定义
$$
g_D(z)=\sup_{v\in D}\langle F(v),z-v\rangle .
$$
若 $D$ 有界且 $F$ 为 Lipschitz，$F$ 在 $D$ 上有界，所以这个上确界有限。取 $D=K$ 时，比较点 $v=z$ 给出 $g_K(z)\ge0$，并由命题 3.5 得 $g_K(z)=0$ 当且仅当 $z$ 是解。对较小的 $D$，$g_D$ 只衡量这部分比较点；即使等于零，也不能一般推出原问题已解。

**定理 3.7（外梯度均值的间隙界）。** 设 $F$ 单调且 $L$-Lipschitz，$0<\tau\le1/L$。给定任意非空有界的 $D\subset K$，对 $N\ge1$ 令 $\bar y_N=N^{-1}\sum_{k=0}^{N-1}y_k$，则
$$
g_D(\bar y_N)\le\frac{\sup_{v\in D}\|x_0-v\|^2}{2\tau N}.
$$
当 $K$ 有界时，取 $D=K$，得到该均值的全可行集间隙为 $O(N^{-1})$。这个结论并不是最后一次迭代点的距离界。

**证明。** 均值 $\bar y_N$ 由凸性可行。固定 $v\in D$，单调性给出 $\langle F(v),y_k-v\rangle\le\langle F(y_k),y_k-v\rangle$。用式 (3.2)，因 $\tau L\le1$，可以删去右端最后的非正项。结果是
$$
2\tau\langle F(v),y_k-v\rangle\le\|x_k-v\|^2-\|x_{k+1}-v\|^2 .
$$
对 $k=0,\ldots,N-1$ 求和，平方距离两两消掉，只剩第一项减最后一项。除以 $2\tau N$ 并用最后一项的非负性，再对 $v\in D$ 取上确界，即得结论。证明只用迭代与比较点，并不预先要求有解；与定理 3.4 不同，端点步长 $\tau=1/L$ 在这个均值估计中允许。

**例题 3.8（可计算的间隙：二维鞍点）。** 取 $K=[-1,1]^2$、$F(x_1,x_2)=(x_2,-x_1)$，它是函数 $x_1x_2$ 的「第一变量梯度、第二变量负梯度」拼起来的算子，单调且为 $1$-Lipschitz。对任意 $z=(z_1,z_2)\in K$、$v\in K$，
$$
\langle F(v),z-v\rangle=v_2z_1-v_1z_2.
$$
在两个独立的区间上取上确界得到 $g_K(z)=|z_1|+|z_2|$，因此唯一解为零。这个例子中，定理 3.7 的间隙界直接控制了可行点到零的距离；并不是每个单调问题都有这样的关系，练习 3.1 就会得到一个四次间隙。

## 继续阅读

- G. M. Korpelevich，[The Extragradient Method for Finding Saddle Points and Other Problems](https://cs.uwaterloo.ca/~y328yu/classics/extragrad.pdf)，外梯度方法的原始著作。
- Arkadi Nemirovski，[Prox-Method with Rate of Convergence $O(1/t)$](https://doi.org/10.1137/S1052623403425629)，把均值的间隙估计推广到更一般的几何。本章只证明欧氏型投影的特例。

## 习题

[查看本章题解](SOLUTIONS.md#第三章)

<div data-mb-exercise="ch03-ex01">

**练习 3.1（间隙不一定随距离成线性变化）。** 在 $K=[-1,1]$ 上取 $F(x)=x^3$。证明算子单调且不是强单调，解为零，并由定义 3.6 精确计算 $g_K(z)$。这个例子能否支持一个常数 $C$，使所有可行点都满足 $|z|\le C g_K(z)$？

</div>

<div data-mb-exercise="ch03-ex02">

**练习 3.2（在方盒上手算一轮）。** 对例题 3.8 的算子取 $x_0=(1,0)$、$\tau=1/2$，计算 $y_0,x_1$，并写出定理 3.7 给出的 $\bar y_N$ 的间隙上界。用实际值核对 $N=1$。

</div>

<div data-mb-exercise="ch03-ex03">

**练习 3.3（旋转例子里的临界步长）。** 沿用例题 3.1 的 $F(x)=Jx$。不用估计，直接从外梯度更新的平方范数倍率计算，哪个正步长使其最小，最小的范数倍率是多少？分别描述 $\tau=1$ 和 $\tau>1$ 时非零初值的迭代。

</div>

<div data-mb-exercise="ch03-ex04">

**练习 3.4（存在性何时自动成立）。** 设 $H$ 有限维、$K$ 非空闭凸且有界、$F:K\to H$ 连续。用有限维的 Brouwer 不动点定理及命题 2.6，证明 $\operatorname{VI}(K,F)$ 至少有一个解。再给一个无界可行集上的连续单调 Lipschitz 反例，其变分不等式无解。

</div>

<div data-mb-exercise="ch03-ex05">

**练习 3.5（有强单调性时，外梯度也线性收敛）。** 设 $F$ 为 $\mu$-强单调且 $L$-Lipschitz，$x_0\in K$、$0<\tau<1/L$，$u$ 为唯一解。由式 (3.2) 推出
$$
\|x_{k+1}-u\|^2
\le \left(1-\tfrac12\min\{1-\tau L,2\tau\mu\}\right)\|x_k-u\|^2.
$$
你的证明应说明如何把 $y_k$ 到解的距离与 $x_k$ 到 $y_k$ 的距离合起来。

</div>
