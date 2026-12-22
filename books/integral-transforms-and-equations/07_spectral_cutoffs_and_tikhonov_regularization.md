# 第七章　带噪第一类方程：截断与 Tikhonov 正则化

假设累计表每一列末位有跳动。若反算时坚持把这些跳动一模一样地解释出来，高频原像可能比真正的流速还大。可只取变化最慢的一两项也不行，原来的细小起伏会全没了。实用的反算先压住噪声，再随着数据变准逐步放回细节。本章比较两种做法：在某个谱位置一刀切掉，或者给每个方向一个连续变化的增益。两种结果都不是带噪方程的精确解；评价它们需要把噪声造成的偏差与主动舍掉细节造成的偏差分开。

## 7.1 截断保留多少方向

沿用第六章的实 Hilbert 空间及奇异系统。设 $y=Ax^\dagger$，$x^\dagger\in(\ker A)^\perp$ 为精确最小范数解；实测数据 $y^\delta=y+e$ 只知道 $\|e\|\le\delta$。此处不假定 $y^\delta$ 自己处在值域。对前 $N$ 个非零方向（$N\ge1$），定义
$$
R_N y^\delta=\sum_{j=1}^N \frac{\langle y^\delta,u_j\rangle}{\sigma_j}v_j,\qquad
P_N x=\sum_{j=1}^N\langle x,v_j\rangle v_j .
$$
奇异值按非增排列。用 $R_Ny=P_Nx^\dagger$，得到
$$
\|R_N y^\delta-x^\dagger\|
\le \frac{\delta}{\sigma_N}+\|(I-P_N)x^\dagger\|. \tag{7.1}
$$
实际上左边平方等于噪声项与尾项范数平方之和，因为前者在保留子空间里，后者在其正交补上。噪声增益 $1/\sigma_N$ 不能普遍缩小：取 $e=\delta u_N$ 就达到。第二项随着 $N$ 增加而不增，但第一项通常增大；不知道尾项衰减多快时，不宜把「尽量多留」作为选参规则。

若非零方向有无穷多个，只要 $N=N(\delta)\to\infty$ 同时 $\delta/\sigma_{N(\delta)}\to0$，式 (7.1) 对每个固定的 $x^\dagger$ 都给出收敛。例如取满足 $\sigma_N\ge\sqrt\delta$ 的最后一个 $N$，小到一定程度的 $\delta>0$ 必有这个 $N$，且 $N\to\infty$。若方向有限，则保留全部非零方向后，尾项为零，逆算连续。

## 7.2 给大范数付代价

**定理 7.1（Tikhonov 的唯一最小点）。** 对任意数据 $g\in G$、$\lambda>0$，泛函
$$
J_\lambda(x)=\|Ax-g\|^2+\lambda\|x\|^2
$$
在 $H$ 上有唯一最小点，且
$$
x_\lambda(g)=\sum_j\frac{\sigma_j}{\sigma_j^2+\lambda}\langle g,u_j\rangle v_j .
\tag{7.2}
$$
其噪声增益满足 $\|x_\lambda(g)-x_\lambda(h)\|\le \|g-h\|/(2\sqrt\lambda)$。该上界在有某个 $\sigma_j=\sqrt\lambda$ 时可以取到。

**证明。** 沿任意方向 $z$ 展开 $J_\lambda(x+sz)$，最小点的一次项必须为零，得到 $(A^*A+\lambda I)x=A^*g$。反过来，若此式成立，则
$$
J_\lambda(x+z)-J_\lambda(x)=\|Az\|^2+\lambda\|z\|^2,
$$
右边在 $z\ne0$ 时严格为正。所以只需构造正规方程的解。右边 $A^*g$ 在 $(v_j)$ 上的系数是 $\sigma_j\langle g,u_j\rangle$，并无核分量。逐项除以 $\sigma_j^2+\lambda$ 即式 (7.2)。不等式 $\sigma^2+\lambda\ge2\sigma\sqrt\lambda$ 使这些增益一致有界，故级数收敛；作用有界算子 $A^*A+\lambda I$ 即得原方程。Parseval 给出噪声增益上界，取 $g-h$ 在达到等号的单个 $u_j$ 方向即可取等。

在无噪的 $g=y$ 上，式 (7.2) 相当于把真解的第 $j$ 项乘 $\sigma_j^2/(\sigma_j^2+\lambda)$。当 $\sigma_j\gg\sqrt\lambda$ 时接近完整保留；当 $\sigma_j\ll\sqrt\lambda$ 时几乎抹去。与截断不同，这里没有把任意一个非零奇异方向彻底删除。

**推论 7.2（固定真解下的收敛）。** 若 $\lambda=\lambda(\delta)\downarrow0$ 且 $\delta/\sqrt{\lambda(\delta)}\to0$，则 $x_{\lambda(\delta)}(y^\delta)\to x^\dagger$，对满足 $\|y^\delta-y\|\le\delta$ 的数据统一成立。

**证明。** 将误差分成含噪与无噪两部分：前者由定理 7.1 控制，后者系数为 $-\lambda\langle x^\dagger,v_j\rangle/(\sigma_j^2+\lambda)$，每个趋零、且绝对值至多原真解系数。先把原系数平方和的尾部压小，再令前面有限项趋零，即得范数收敛。

## 7.3 什么样的真解允许写出速率

仅知道真解在 $H$ 里，式 (7.1) 的尾项可以降得很慢。要在给定噪声上限时给出数值精度，需要对难测方向上的真解大小额外约束。一个自然的条件是，存在 $w\in H$ 与 $\nu>0$，使得
$$
x^\dagger=(A^*A)^\nu w
:=\sum_j \sigma_j^{2\nu}\langle w,v_j\rangle v_j,\qquad \|w\|\le M .
\tag{7.3}
$$
核上的分量记为零。这个由谱定义的条件称为源条件；它不是关于数据噪声的假设。在 $\sigma_j<1$ 的方向上，$\nu$ 越大，式 (7.3) 对同一个 $M$ 所允许的真解系数就越小。

**命题 7.3（噪声与偏差的平衡）。** 在式 (7.3) 下，若 $0<\nu\le1$，则
$$
\|x_\lambda(y^\delta)-x^\dagger\|
\le \frac{\delta}{2\sqrt\lambda}+M\lambda^\nu .
\tag{7.4}
$$
对 $M,\delta>0$，取 $\lambda=(\delta/M)^{2/(2\nu+1)}$，右边不超过
$$
\tfrac32 M^{1/(2\nu+1)}\delta^{2\nu/(2\nu+1)}.
\tag{7.5}
$$
若 $\nu>1$，对同一方法可以将式 (7.4) 的偏差项换成 $M\lambda\|A\|^{2(\nu-1)}$，但一般不能仍换成 $M\lambda^\nu$。

**证明。** 用式 (7.2) 与式 (7.3)，无噪误差中乘到 $\langle w,v_j\rangle$ 上的绝对系数为
$$
\frac{\lambda\sigma_j^{2\nu}}{\sigma_j^2+\lambda}
=\lambda^\nu\frac{q^\nu}{1+q},\qquad q=\sigma_j^2/\lambda .
$$
当 $0<\nu\le1$ 且 $q\le1$ 时，$q^\nu\le1$；当 $q\ge1$ 时，$q^\nu\le q$。两段均给出比值至多 $1$。再用 Parseval 得偏差项，与定理 7.1 的噪声项相加得式 (7.4)，代入所选 $\lambda$ 得式 (7.5)。若 $\nu>1$，将系数改写作 $\lambda\sigma_j^{2(\nu-1)}\sigma_j^2/(\sigma_j^2+\lambda)$，得到所说的线性偏差界。在某个固定非零奇异方向上，偏差本身就与 $\lambda$ 同阶；第 7.4 题会直接算出这件事。

## 7.4 噪声的限制并不都能靠换算法消除

以命题 6.3 的累计积分为例，设 $0<\delta<M\sigma_1^{2\nu+1}$，$\nu>0$。记 $q=(\delta/M)^{1/(2\nu+1)}$，取第一个 $\sigma_n\le q$ 的 $n$，则 $n\ge2$。式 (6.4) 给出 $\sigma_n/\sigma_{n-1}\ge1/3$，所以 $\sigma_n>q/3$。考虑两个真解
$$
x_\pm=\pm M\sigma_n^{2\nu}v_n .
$$
它们都满足式 (7.3)，实际信号分别是 $\pm M\sigma_n^{2\nu+1}u_n$，两者都在零数据的 $\delta$ 邻域内。若只给定零数据，任意确定性的反算方法必须给出同一个结果 $\widehat x(0)$。由三角不等式，这一个结果与 $x_+,x_-$ 的两误差中至少有一个不小于两真解距离的一半，也就是
$$
M\sigma_n^{2\nu}\ge 3^{-2\nu}M^{1/(2\nu+1)}\delta^{2\nu/(2\nu+1)} .
\tag{7.6}
$$
因此对累计积分，式 (7.5) 的速率在取这整个源条件类的最坏误差时不能提高其噪声幂次（$0<\nu\le1$）；这不是说每一条实际流速都这么难反算。比较的是同一个噪声上限下，是否有两条合格的真解根本无法用数据辨开。

## 习题

[查看本章题解](SOLUTIONS.md#第七章)

<div data-mb-exercise="ch07-ex01">

**练习 7.1。** 在 $\mathbb R^2$ 中取 $A=\mathrm{diag}(1,1/4)$、$g=(2,1/2)$、$\lambda=1/16$。求保留一项、两项的截断结果及 Tikhonov 结果。若给第二个数据坐标再加误差 $\delta$，三个结果分别改变多少？

</div>

<div data-mb-exercise="ch07-ex02">

**练习 7.2。** 对累计积分 $V$ 设 $x^\dagger=\sum_{n\ge1}n^{-3/2}v_n$。用积分比较给出截断偏差的上下界，并验证在 $0<\delta\le1$ 时取 $N=\lceil\delta^{-1/2}\rceil$，式 (7.1) 的总误差至多 $(1/\sqrt2+2\pi)\sqrt\delta$。

</div>

<div data-mb-exercise="ch07-ex03">

**练习 7.3。** 在 $\nu=1$ 且 $\delta,M>0$ 时，求使式 (7.4) 右边最小的 $\lambda$，并算最小的右侧值。说明这算出的是对真误差的界，还是对每份实际数据都最优的正则参数。

</div>

<div data-mb-exercise="ch07-ex04">

**练习 7.4。** 固定一个非零奇异方向 $v_k$ 和 $\nu>1$，取 $w=v_k$，无噪数据 $y=A(A^*A)^\nu w$。算 $x_\lambda(y)$ 的偏差，证明它除以 $\lambda$ 后有正极限。由此解释为什么对于任意常数 $C$，都不能对所有足够小的 $\lambda$ 写 $\|x_\lambda(y)-x^\dagger\|\le C\lambda^\nu\|w\|$。

</div>

<div data-mb-exercise="ch07-ex05">

**练习 7.5。** 对任意有无穷多个奇异值的紧 $A$，假设式 (7.3) 成立，$\nu>0$，且 $0<\delta<M\sigma_1^{2\nu+1}$。令 $q=(\delta/M)^{1/(2\nu+1)}$，取满足 $\sigma_N\ge q$ 的最后一个 $N$。证明截断误差至多 $2 M^{1/(2\nu+1)}\delta^{2\nu/(2\nu+1)}$。为什么这在累计积分上与式 (7.6) 匹配，即使 $\nu>1$？

</div>
