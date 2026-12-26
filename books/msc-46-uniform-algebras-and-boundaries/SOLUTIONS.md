# 习题解答

## 第一章　边界上的函数为什么还能在孔里取值

<div data-mb-solution="sol-uniform-algebra-01-01" data-mb-for="uniform-algebra-01-01">

**1.1** 对每个 $j$，多项式 $\ell_j(z)=\prod_{i\ne j}(z-z_i)/(z_j-z_i)$ 在 $z_j$ 取一，在其余各点取零。有限集上的任意函数都是这些限制的线性组合，故 $P(K)=C(K;\mathbb C)$。而 $q(z)=\prod_{j=1}^m(z-z_j)$ 在 $K$ 上为零，任何 $z\notin K$ 均有 $|q(z)|>\|q\|_K=0$，所以凸包等于 $K$。定理 1.1 给出所有字符，恰为在各 $z_j$ 的取值泛函。

</div>

<div data-mb-solution="sol-uniform-algebra-01-02" data-mb-for="uniform-algebra-01-02">

**1.2** 最大模原理把闭圆盘 $\{|z-c|\leq R\}$ 放入 $\widehat K$，多项式 $p(z)=z-c$ 排除满足 $|z-c|>R$ 的点，所以凸包恰是该闭圆盘。取一致逼近原函数的多项式列，把最大模原理用在两个多项式之差，可知它在整个闭圆盘上一致 Cauchy。极限给出连续且盘内解析的延拓。由最大模原理，延拓在闭盘的最大模等于原函数在圆周上的上确界范数。

</div>

<div data-mb-solution="sol-uniform-algebra-01-03" data-mb-for="uniform-algebra-01-03">

**1.3** 对 $\zeta\ne0$，在 $z=(\zeta+\zeta^{-1})/2$ 处，递推式及前两项给

$$
T_n(z)=\frac{\zeta^n+\zeta^{-n}}{2}.
$$

确切地说，将右式乘 $\zeta+\zeta^{-1}$ 后减去前一项，正好得到下一项。若 $z=\cos\theta\in[-1,1]$，取 $\zeta=e^{i\theta}$ 得 $T_n(z)=\cos(n\theta)$，故 $\|T_n\|_{[-1,1]}\leq1$。反过来，若 $w\notin[-1,1]$，方程 $\zeta^2-2w\zeta+1=0$ 的两根互为倒数。任一根若模为一，则 $w=(\zeta+\zeta^{-1})/2$ 落在实区间内，矛盾。于是可选择 $|\zeta|>1$ 的根，且 $|T_n(w)|\geq(|\zeta|^n-|\zeta|^{-n})/2\to\infty$。取充分大的 $n$，多项式 $T_n$ 把 $w$ 排除在凸包之外。

</div>

<div data-mb-solution="sol-uniform-algebra-01-04" data-mb-for="uniform-algebra-01-04">

**1.4** 每个多项式在外圈上的上确界已经控制整个闭盘，而外圈属于 $K_r$，所以 $\|p\|_{\mathbb T}=\|p\|_{K_r}$。因此 $\widehat K_r=\overline{\mathbb D}$，其中排除闭盘外的点可再用 $p(z)=z$。极大理想空间由定理 1.1 与这个闭盘同胚。限制在多项式上等距，故延到 $P(K_r)$ 后仍等距。任一在外圈上一致收敛的多项式列，由这个等距关系在 $K_r$ 上也一致 Cauchy，所以限制映射达到 $P(\mathbb T)$ 的每个元素，得到等距代数同构。

</div>

<div data-mb-solution="sol-uniform-algebra-01-05" data-mb-for="uniform-algebra-01-05">

**1.5** 若 $|a|\leq1$，字符 $\chi_a$ 把 $z-a$ 送到零，故该元素不可逆。若 $|a|>1$，可将 $(z-a)^{-1}$ 写成 $-a^{-1}\sum_{n\geq0}(z/a)^n$，级数在闭单位圆盘上一致收敛，所以它的限制属于 $P(\mathbb T)$。

对任意多项式 $p$，圆周上 $|\bar\zeta-p(\zeta)|=|1-\zeta p(\zeta)|$。多项式 $1-zp(z)$ 在零点取一，故由最大模原理，$\|\bar\zeta-p(\zeta)\|_{\mathbb T}\geq1$。这个下界经一致极限也适用于 $P(\mathbb T)$ 的每个元素。取零函数达到距离一，所以所求距离为一。

</div>

## 第二章　一个环域为什么有时需要保留两圈边界

<div data-mb-solution="sol-uniform-algebra-02-01" data-mb-for="uniform-algebra-02-01">

**2.1** 对 $x_0\in X$，取 $p(x)=(1+d(x,x_0))^{-1}$。它连续，在 $x_0$ 取一，在其余点取严格小于一的正值。由引理 2.1，每个闭范数边界必须包含整个 $X$。$X$ 自身显然是范数边界，因而就是最小者。

</div>

<div data-mb-solution="sol-uniform-algebra-02-02" data-mb-for="uniform-algebra-02-02">

**2.2** 若某个 Borel 概率 $\mu$ 表示 $a$ 处的取值，则对 $n\geq0$ 有 $\int\zeta^n\,d\mu=a^n$。因为 $\mu$ 为实非负测度，取共轭给 $\int\bar\zeta^n\,d\mu=\bar a^n$。这些与 Poisson 概率 $\nu_a$ 的矩相同，所以两者在所有三角多项式上积分相等。

对圆周上任意连续函数，以 Fejér 核作角度卷积，每次都得到三角多项式，因为核是有限指数和。与定理 2.2 的小角度一致连续和远角度核质量估计相同，卷积在整个圆周上一致逼近这个函数。故两概率对所有连续函数积分相同。若 $F\subseteq\mathbb T$ 非空闭，连续函数 $\max\{0,1-n\,d(\zeta,F)\}$ 逐点下趋于 $\mathbf1_F$，有界收敛给两概率在 $F$ 上相同。闭集生成 Borel $\sigma$ 代数，有限测度唯一性遂给 $\mu=\nu_a$。

</div>

<div data-mb-solution="sol-uniform-algebra-02-03" data-mb-for="uniform-algebra-02-03">

**2.3** 在 Fejér 平均中，指数 $m$ 和 $-k$ 分别得到因子 $1-m/(N+1)$ 与 $1-k/(N+1)$。所以

$$
f_N(z)=\left(1-\frac{m}{N+1}\right)z^m
+\left(1-\frac{k}{N+1}\right)z^{-k}.
$$

因为在 $K_r$ 上 $|z^m|\leq1$、$|z^{-k}|\leq r^{-k}$，所求误差至多为 $(m+kr^{-k})/(N+1)$。

</div>

<div data-mb-solution="sol-uniform-algebra-02-04" data-mb-for="uniform-algebra-02-04">

**2.4** 在半径 $r$ 的圆周上，$|1-zp(z)|=r|z^{-1}-p(z)|$。由最大模原理，$1=|1-0p(0)|\leq \sup_{|z|=r}|1-zp(z)|$。故对每个多项式 $p$，有 $\|z^{-1}-p\|_{K_r}\geq1/r$。对一致极限也保留这个下界，而零函数给出 $\|z^{-1}\|_{K_r}=1/r$，于是距离恰是 $1/r$。这给出 $A(K_r)$ 中一个确实不在 $P(K_r)$ 中的函数。

</div>

<div data-mb-solution="sol-uniform-algebra-02-05" data-mb-for="uniform-algebra-02-05">

**2.5** 在 $A(K_r)$ 中，$z-a$ 若在 $K_r$ 内有零点便不可逆，否则其倒数在 $K_r$ 连续且在开环域内解析，因而属于该代数。所以谱为 $K_r$。在 $P(K_r)$ 中，只要 $|a|\leq1$，定理 1.1 给的字符 $\chi_a$ 就把 $z-a$ 送到零。若 $|a|>1$，其倒数可用几何级数在 $K_r$ 上一致逼近，因此在 $P(K_r)$ 中可逆。这个代数中的谱为闭单位圆盘。

当 $|a|=r$ 时，$a$ 实际落在内圈，两个代数中都不能求逆。当 $|a|<r$ 时，在环域代数中的倒数合法，而多项式闭包中的相应字符仍然看得到孔内的零点，故后者不能求逆。

</div>
