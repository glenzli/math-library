# 第二十四章　一维 Potts 环的转移矩阵与精确的颜色对比关联

此前已讨论平均场 Potts 模型的多色对称破缺及共存行为，也讨论过二色 Ising 环的转移矩阵。把 Potts 模型放到一维有限闭环上，空间拓扑与平均场耦合完全不同，但有一个好处：其转移矩阵的所有非平凡颜色方向共享同一个本征值，可以完整求出任意距离的颜色关联。这个精确例子有助于分清局部耦合、有限环上的返回路径与真正无穷系统中的长程有序。

## 24.1 颜色对称的有限环

给定颜色数 $q\ge2$、环长 $n\ge3$，每个位置的颜色为 $\sigma_i\in\{1,\ldots,q\}$，采用周期边界 $\sigma_n=\sigma_0$。令无量纲耦合 $K\ge0$，定义构型权重

$$
w(\sigma)=\exp\left(K\sum_{i=0}^{n-1}\mathbf1_{\{\sigma_i=\sigma_{i+1}\}}\right).
$$

配分函数为 $Z_n=\sum_\sigma w(\sigma)$，概率为对应权重除以 $Z_n$。设 $v=e^K\ge1$。相邻颜色的转移矩阵 $T$ 满足 $T_{ab}=v$ 当 $a=b$，否则 $T_{ab}=1$。因此

$$
T=(v-1)\operatorname{Id}+J,\qquad J_{ab}=1.
$$

记

$$
P=\frac1q J,\qquad Q=\operatorname{Id}-P.
$$

它们分别是到常量颜色向量空间及零均值颜色向量空间的正交投影。由于 $J=qP$，有谱分解

$$
T=\lambda_0P+\lambda_1Q,\quad
\lambda_0=v+q-1,\quad \lambda_1=v-1.
$$

定义比率 $\theta=\lambda_1/\lambda_0$，有限 $K$ 时 $0\le\theta<1$，且 $\operatorname{tr}P=1$、$\operatorname{tr}Q=q-1$。

**命题 24.1（有限环配分函数）。** 有

$$
Z_n=\operatorname{tr}(T^n)=\lambda_0^n+(q-1)\lambda_1^n
=\lambda_0^n[1+(q-1)\theta^n].
$$

**证明。** 将矩阵乘积的迹展开为 $n$ 个颜色位置上的求和，得到

$$
\operatorname{tr}(T^n)=\sum_{\sigma_0,\ldots,\sigma_{n-1}}
T_{\sigma_0\sigma_1}\cdots T_{\sigma_{n-1}\sigma_0},
$$

每项恰为该构型的权重。再使用 $P^2=P,Q^2=Q,PQ=QP=0$，得 $T^n=\lambda_0^nP+\lambda_1^nQ$，求迹即得公式。$\square$

由于 $\lambda_0>0$ 且 $\theta<1$，对于任意固定有限耦合，

$$
\lim_{n\to\infty}\frac1n\log Z_n=\log(e^K+q-1).
$$

右端对实数 $K$ 解析。因此这个一维有限相同耦合模型的每点对数配分函数极限没有平均场模型中的有限正温共存奇点。这个结论只针对这里指定的近邻闭环及其固定参数极限；不同的相互作用图可以有不同相变。

## 24.2 颜色对比的精确关联

与仅用颜色编号作读数相比，采用零均值的对比函数更能体现所有颜色方向的平等性。取实函数 $f:\{1,\ldots,q\}\to\mathbb R$，满足 $\sum_a f(a)=0$，记

$$
s_f^2=\frac1q\sum_a f(a)^2.
$$

由于 Gibbs 分布在任意颜色置换下不变，每个位置的单点颜色分布均匀，故 $\mathbb Ef(\sigma_i)=0$、$\mathbb E f(\sigma_i)^2=s_f^2$。令 $D_f=\operatorname{diag}(f(1),\ldots,f(q))$。

**定理 24.2（有限环对比关联）。** 对整数 $0\le r\le n$，

$$
\mathbb E[f(\sigma_0)f(\sigma_r)]
=s_f^2\frac{\theta^r+\theta^{n-r}+(q-2)\theta^n}
{1+(q-1)\theta^n}.
$$

当 $\theta=0$ 时约定 $\theta^0=1$；周期性令 $\sigma_n=\sigma_0$。

**证明。** 将两点读数插入转移矩阵求和，可写成

$$
\mathbb E[f(\sigma_0)f(\sigma_r)]
=\frac{\operatorname{tr}(D_fT^r D_fT^{n-r})}{Z_n}.
$$

这一式可通过逐项展开迹与 Gibbs 权重核对。对于两个投影，$PD_fP=0$，因为 $P$ 投影到全一向量张成的直线，而该向量方向上的平均读数为零。同时，

$$
\operatorname{tr}(D_fPD_fQ)=\operatorname{tr}(PD_f^2)=s_f^2,
$$

因为将 $Q=\operatorname{Id}-P$ 展开后，扣除项 $\operatorname{tr}(D_fPD_fP)=0$。同理 $\operatorname{tr}(D_fQD_fP)=s_f^2$；又

$$
\operatorname{tr}(D_fQD_fQ)=\operatorname{tr}(D_f^2)-2s_f^2
=(q-2)s_f^2.
$$

将 $T^m=\lambda_0^mP+\lambda_1^mQ$（含 $m=0$ 时的投影之和）代入迹表达式，常量-常量项为零，两个交叉项分别贡献 $\lambda_0^r\lambda_1^{n-r}s_f^2$ 及 $\lambda_1^r\lambda_0^{n-r}s_f^2$，剩余非平凡-非平凡项贡献 $(q-2)\lambda_1^ns_f^2$。除以配分函数并提出 $\lambda_0^n$，即得结论。$\square$

有限环关联包含沿两方向走过距离 $r,n-r$ 的项，同时在颜色数大于二时多一个 $(q-2)\theta^n$ 项。不能仅把二色环的相关公式在分母中加上颜色数就认为得到了多色情形。

从对比读数也可以恢复两点同色概率。令 $f_a(b)=\mathbf1_{\{b=a\}}-1/q$。对每个 $a$，$s_{f_a}^2=(q-1)/q^2$，且

$$
\mathbf1_{\{\sigma_0=\sigma_r\}}-\frac1q
=\sum_{a=1}^q f_a(\sigma_0)f_a(\sigma_r).
$$

因此

$$
\Pr(\sigma_0=\sigma_r)
=\frac1q+\frac{q-1}{q}
\frac{\theta^r+\theta^{n-r}+(q-2)\theta^n}{1+(q-1)\theta^n}.
$$

这给出从颜色对比到不依赖编号的同色概率的直接转换。

## 24.3 平均颜色对比的方差

定义整环平均对比 $M_n(f)=n^{-1}\sum_{i=0}^{n-1}f(\sigma_i)$。平移对称与单点均值为零给出

$$
\operatorname{Var}(M_n(f))
=\frac1n\sum_{r=0}^{n-1}\mathbb E[f(\sigma_0)f(\sigma_r)].
$$

将定理24.2 代入，并分别对 $\theta^r$、$\theta^{n-r}$ 求有限等比和，得到

$$
\operatorname{Var}(M_n(f))
=\frac{s_f^2}{n[1+(q-1)\theta^n]}
\left[
\frac{(1+\theta)(1-\theta^n)}{1-\theta}
+n(q-2)\theta^n
\right].
$$

在固定 $K<\infty$ 时，$\theta<1$，所以 $n\operatorname{Var}(M_n(f))$ 趋于有限值 $s_f^2(1+\theta)/(1-\theta)$。对距离 $r$ 固定、环长趋无穷的两个点，关联趋于 $s_f^2\theta^r$。若 $0<\theta<1$，其指数衰减尺度为

$$
\xi(K)=-\frac1{\log\theta}.
$$

当 $K=0$，独立均匀颜色使 $\theta=0$，不同位置立即不相关。随着耦合增大，$\theta$ 接近一，关联长度变长。如果关联长度同时与环长同阶，就不能直接忽略有限环中的回绕项；下一章将通过稀少变色边计数得到这一联合极限。

## 习题

<div data-mb-exercise="ch24-ex01">

令 $q=3,n=4,v=e^K=2$，求转移矩阵的两个本征值、配分函数及比率 $\theta$。

</div>

<div data-mb-exercise="ch24-ex02">

沿用第一题，取颜色对比 $f(1)=1,f(2)=-1,f(3)=0$。求距离一和距离二处的两点对比关联。

</div>

<div data-mb-exercise="ch24-ex03">

在三个颜色、五点闭环、耦合 $K=0$ 时，使用定理计算在任意两个不同位置处的同色概率，并解释两者独立均匀的原因。

</div>

<div data-mb-exercise="ch24-ex04">

证明当 $q=2$ 时，以标签 $s_i=\pm1$ 表示两种颜色，Potts 权重等价于 Ising 权重的一个常数倍。说明耦合参数之间的关系，并在有限环关联公式中核对第十一章的二色形式。

</div>

<div data-mb-exercise="ch24-ex05">

证明固定 $K<\infty$ 时，$n\operatorname{Var}(M_n(f))$ 的极限为 $s_f^2(1+\theta)/(1-\theta)$。若取 $q=3,v=2$ 与第二题的对比，求该极限的具体值。

</div>
