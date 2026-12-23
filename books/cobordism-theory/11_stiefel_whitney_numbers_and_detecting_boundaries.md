# 第十一章　Stiefel–Whitney 数与非定向边界

第七章用欧拉示性数的奇偶决定了闭曲面能不能作为一个非定向边界。但如果把这个检验照搬到四维，两个奇数相加就得到偶数，可能会掩盖两个完全不同的阻碍。本章从切丛的特征类取得一组读数。边界切丛多加一条平凡法线后，就是填充切丛的限制；于是它的特征类能够延到内部，而边界的基本类在内部恰变为零。这条短证明适用于多个不同的特征数。我们再亲自算两种四维实射影例子，看清楚欧拉奇偶到底漏掉了什么。

## 11.1 从一个上同调类读出一个数

本章上同调与基本类均取 $\mathbb F_2=\mathbb Z/2$ 系数；闭流形不需要选定向。对实向量丛 $E$，记 $w_j(E)\in H^j(M;\mathbb F_2)$ 为第 $j$ 个 Stiefel–Whitney 类，$w(E)=1+w_1(E)+w_2(E)+\cdots$。把特征类的构造留给特征类教材，这里只用以下性质：拉回自然性，Whitney 乘积公式 $w(E\oplus F)=w(E)w(F)$，平凡丛总类为 $1$，以及实线丛的总类仅为 $1+w_1$。其中 $w_1$ 是线丛保持方向的阻碍；序号等于丛秩的顶类等于模二 Euler 类。可对照 [Denis Auroux 的 Stiefel–Whitney 类讲义](https://people.math.harvard.edu/~auroux/215Bs12/08%20Stiefel-Whitney%20classes.pdf#page=3)。

给定闭光滑 $n$ 维流形 $M$ 和正整数列 $\lambda=(j_1,\ldots,j_s)$，要求 $\sum_{\nu=1}^s j_\nu=n$，定义**Stiefel–Whitney 数**
$$
w_\lambda[M]=
\big\langle w_{j_1}(TM)\smile\cdots\smile w_{j_s}(TM),[M]_2\big\rangle\in\mathbb F_2.
\tag{11.1}
$$
$\lambda$ 表示一个次数分拆，而 $w_j$ 单独是某个上同调类，不是数；只有把总次数配到 $n$ 才能与基本类配对。模二系数使这些因子的顺序无关。不连通时按连通分支求和。最高单项 $\langle w_n(TM),[M]_2\rangle$ 是 $\chi(M)$ 的奇偶：顶类计一般位置切向量场的零点模二，Poincaré–Hopf 定理给出同样的奇偶（不可定向时局部指标仍可定义，同时反转源与目标方向不改变它）。

## 11.2 核心证明：类能进去，边界基本类进不去

**定理 11.1（非定向边界的特征数）。** 若 $M$ 是紧光滑 $(n+1)$ 维流形 $W$ 的整个边界，所有 $w_\lambda[M]$ 都是零。每个这样的数给出 $\Omega_n^{\mathrm O}\to\mathbb F_2$ 的群同态。

**证明。** 令 $i:M\hookrightarrow W$。边界领圈提供一条全局非零法向，故 $i^*TW\cong TM\oplus\underline{\mathbb R}$。由拉回自然性与 Whitney 公式，$w_j(TM)=i^*w_j(TW)$。把 $W$ 上相应类的乘积记为 $u_\lambda\in H^n(W;\mathbb F_2)$，于是
$$
w_\lambda[M]=\langle i^*u_\lambda,[M]_2\rangle
=\langle u_\lambda,i_*[M]_2\rangle .
$$
在相对同调长正合列中，$\partial[W,M]_2=[M]_2$（不连通时按所有边界分支相加），故 $i_*[M]_2=0$。所得特征数为零。如果 $M_0,M_1$ 由非定向配边连接，整个边界是不交并 $M_0\sqcup M_1$，所以两者读数模二之和为零，即读数相等。再由不交并可加性即得同态。证毕。

这里证明的是不为零就不能填，并未证明所有读数为零时的高维反向判据。第七章二维的充分性来自单独的曲面分类和显式造法。

## 11.3 实射影空间怎样把特征数变成系数

在 $\mathbb{RP}^m$ 上记 $\gamma$ 为重言实线丛，纤维是对应的直线。写 $a=w_1(\gamma)$。$\mathbb{RP}^m$ 的标准胞腔结构每一维有一个胞腔，模二边界为零，所以各阶直到 $m$ 维数均为一。还要查明乘法：线性泛函限制到每条直线，给 $\gamma^*$ 的截面；其横截零集是一个射影超平面，模二对偶为 $a$。选择独立的 $m$ 条线性方程，相应超平面横截在唯一射影点，故 $\langle a^m,[\mathbb{RP}^m]_2\rangle=1$。所有低次幂也非零，得到环 $\mathbb F_2[a]/(a^{m+1})$。

把一条直线 $\ell$ 附近的直线写为小线性映射 $\ell\to\ell^\perp$ 的图，给出 $T\mathbb{RP}^m\cong\operatorname{Hom}(\gamma,\gamma^\perp)$。添上 $\operatorname{Hom}(\gamma,\gamma)$ 这一平凡线丛，合成 $\operatorname{Hom}(\gamma,\underline{\mathbb R}^{m+1})$；用 Euclidean 度量认出 $\gamma^*\cong\gamma$，于是
$$
T\mathbb{RP}^m\oplus\underline{\mathbb R}
\cong (m+1)\gamma,\qquad
w(T\mathbb{RP}^m)=(1+a)^{m+1}.
\tag{11.2}
$$
取 $a^m$ 的系数就能算特征数，余下的计算全在截断多项式环里。对直积，切丛是两因子切丛拉回的直和，因此用同一个乘积规则，只是变量分开。

**例题 11.2（同一欧拉奇偶，不同边界阻碍）。** 对 $\mathbb{RP}^4$，总类为 $1+a+a^4$，故 $w_1^4$ 的读数为 $1$，$w_2^2$ 为 $0$。对 $\mathbb{RP}^2\times\mathbb{RP}^2$，设从两个因子拉回的类为 $u,v$，有 $u^3=v^3=0$，且 $\langle u^2v^2,[\mathbb{RP}^2\times\mathbb{RP}^2]_2\rangle=1$。总类为 $(1+u+u^2)(1+v+v^2)$，所以
$$
w_1^4=(u+v)^4=0,\qquad
w_2^2=(u^2+uv+v^2)^2=u^2v^2 .
$$
两个流形各自 $\chi=1$；取不交并后 $\chi=2$ 是偶数，但 $w_1^4$ 与 $w_2^2$ 的读数各为 $1$。所以不能只靠欧拉奇偶判定四维填充，甚至两个各自奇数的流形也不一定能互相抵消。

## 习题

[查看本章题解](SOLUTIONS.md#第十一章)

<div data-mb-exercise="ch11-ex01">

**练习 11.1。** 求 $\mathbb{RP}^3$ 所有正次切丛 Stiefel–Whitney 类，并说明用本章读数可以和不可以推出什么。

</div>

<div data-mb-exercise="ch11-ex02">

**练习 11.2。** 在 $\mathbb{RP}^6$ 上依次计算由 $w_1^6,w_2^3,w_3^2,w_2w_4,w_6$ 给出的五个数。该流形可非定向填充吗？

</div>

<div data-mb-exercise="ch11-ex03">

**练习 11.3。** 证明 $\mathbb{RP}^2\times S^2$ 的所有切丛特征数为零，再给出独立的几何填充。不要求填充可定向。

</div>

<div data-mb-exercise="ch11-ex04">

**练习 11.4。** 求 $\mathbb{CP}^2$ 的 $w_2^2$ 与 $w_4$ 读数。可用事实：复向量丛的底层实丛，其偶数阶 $w_{2j}$ 是 $c_j$ 的模二化，奇数阶为零。此处结论相较上一章的签名阻碍多推出什么？

</div>

<div data-mb-exercise="ch11-ex05">

**练习 11.5。** 在 $(\mathbb{RP}^2)^3$ 上计算 $w_1^6,w_2^3,w_3^2,w_6$ 的读数；它与 $\mathbb{RP}^6$ 是否非定向配边？只允许用定义和本章的公式，不使用高维分类。

</div>
