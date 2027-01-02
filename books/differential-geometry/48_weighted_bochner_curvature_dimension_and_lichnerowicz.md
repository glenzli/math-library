# 第四十八章　加权 Bochner 恒等式、曲率维数与 Lichnerowicz 谱估计

本章研究固定黎曼度量及光滑加权测度所定义的扩散算子。Hessian 修正的 Ricci 张量 $\operatorname{Ric}+\nabla^2 f$ 在加权 Bochner 恒等式中自然出现。由此建立有限有效维数及无穷有效维数的曲率维数不等式，导出加权 Lichnerowicz 特征值估计，继而得到 Poincaré 不等式。

## 48.1　加权测度与对称扩散算子

设 $(M^n,g)$ 为紧致、连通、无边界的光滑黎曼流形，$n\ge2$。取光滑实值函数 $f$，令

$$
 d\mu=Z^{-1}e^{-f}\,d\operatorname{vol}_g,\qquad
 Z=\int_M e^{-f}\,d\operatorname{vol}_g>0.
$$

这是概率测度。约定 $\Delta=\operatorname{div}\nabla$（采用非正谱的符号），定义加权算子

$$
 L u=\Delta u-\langle\nabla f,\nabla u\rangle.
 \tag{48.1}
$$

对任意光滑实函数 $u,v$，普通散度定理（如底流形非定向则使用体积密度版本）应用于 $v e^{-f}\nabla u$，因无边界项，得到

$$
 \boxed{\int_M vL u\,d\mu=-\int_M\langle\nabla v,\nabla u\rangle\,d\mu.}
 \tag{48.2}
$$

因此 $L$ 在测度 $\mu$ 下对称且非正，常数函数属于其核。若 $Lu=0$，取 $v=u$ 得梯度平方的积分为零，由连通性知 $u$ 为常数。此积分结构要求算子与测度相匹配；若将普通 Laplace 算子 $\Delta$ 与 $d\mu$ 配合使用，一般不具有 (48.2) 的性质。

定义双线性形式 $\Gamma(u,v)=\langle\nabla u,\nabla v\rangle$，简记 $\Gamma(u)=\Gamma(u,u)$。由微分乘积式，对于任意在 $u$ 值域的邻域中定义的光滑实函数 $\Phi$，

$$
 L(uv)-uLv-vLu=2\Gamma(u,v),\qquad
 L\Phi(u)=\Phi'(u)Lu+\Phi''(u)\Gamma(u).
 \tag{48.3}
$$

这给出了加权扩散算子的乘积公式及链式法则。

## 48.2　加权 Bochner 恒等式与 Bakry–Émery Ricci 张量

定义 Bakry–Émery Ricci 张量

$$
 \operatorname{Ric}_f=\operatorname{Ric}+\nabla^2 f .
$$

**定理 48.1（加权 Bochner 恒等式）。** 对任意光滑 $u$ 有

$$
 \boxed{\tfrac12 L|\nabla u|^2
    =|\nabla^2u|^2+\langle\nabla u,\nabla Lu\rangle
       +\operatorname{Ric}_f(\nabla u,\nabla u).}
 \tag{48.4}
$$

**证明。** 普通 Bochner 恒等式
$\tfrac12\Delta|\nabla u|^2=|\nabla^2u|^2+\langle\nabla u,\nabla\Delta u\rangle+\operatorname{Ric}(\nabla u,\nabla u)$
可由第三十章的曲率符号直接核对：在一点取正规正交标架，由度量相容性得
$$
\tfrac12\Delta|du|^2=|\nabla du|^2+\langle du,\operatorname{tr}_g\nabla^2du\rangle .
$$
根据第44章已复核的 Hessian 散度公式（由第三十章一形式协变导数交换式推出），$\operatorname{tr}_g\nabla^2du=d\Delta u+\operatorname{Ric}^\sharp du$，而 $\nabla du=\nabla^2u$，代入即得上述普通 Bochner 恒等式。加权算子的额外左项为
$-\tfrac12\langle\nabla f,\nabla|\nabla u|^2\rangle=-\nabla^2u(\nabla f,\nabla u)$。
另一方面由 (48.1)，

$$
 \begin{aligned}
 \langle\nabla u,\nabla\Delta u\rangle
 &=\langle\nabla u,\nabla Lu\rangle
      +\nabla^2 f(\nabla u,\nabla u)
      +\nabla^2u(\nabla u,\nabla f).
 \end{aligned}
$$

对称 Hessian 中含 $\nabla^2u$ 的两个附加项恰抵消，得到 (48.4)。证毕。

用 $\Gamma_2(u)=\tfrac12 L\Gamma(u)-\Gamma(u,Lu)$ 记号，恒等式可写为

$$
 \Gamma_2(u)=|\nabla^2u|^2+\operatorname{Ric}_f(\nabla u,\nabla u).
 \tag{48.5}
$$

该恒等式将加权曲率条件转化为扩散算子的二次型估计。

## 48.3　有限及无穷有效维数的曲率维数不等式

对实数 $N>n$，定义有限有效维数修正

$$
 \operatorname{Ric}_f^N
   =\operatorname{Ric}+\nabla^2 f-\frac{df\otimes df}{N-n}.
 \tag{48.6}
$$

令 $N=\infty$ 时，约定相应张量为 $\operatorname{Ric}_f$。在 $N=n$ 的情形，本章仅在 $f$ 为常值时采用通常 Ricci 张量，而不直接对分母为零的表达式赋值。

若实数 $K$ 满足 $\operatorname{Ric}_f^N\ge K g$（二次型比较，以下先取有限 $N>n$），则由 (48.5)，

$$
 \Gamma_2(u)\ge|\nabla^2u|^2+K\Gamma(u)
                         +\frac{\langle\nabla f,\nabla u\rangle^2}{N-n}.
$$

记 $a=\Delta u,\ b=\langle\nabla f,\nabla u\rangle$。根据 Hessian 的迹不等式与加权 Cauchy 不等式，

$$
 |\nabla^2 u|^2+\frac{b^2}{N-n}
   \ge \frac{a^2}{n}+\frac{b^2}{N-n}
   \ge \frac{(a-b)^2}{N}.
 \tag{48.7}
$$

其中后一式可把 $a-b$ 看作向量 $(a/\sqrt n,-b/\sqrt{N-n})$ 与 $(\sqrt n,\sqrt{N-n})$ 的内积。故

$$
 \boxed{\Gamma_2(u)\ge K\Gamma(u)+\frac{(Lu)^2}{N}.}
 \tag{48.8}
$$

这称为 $CD(K,N)$（曲率维数）不等式。对 $\operatorname{Ric}_f\ge Kg$，不需有限 $N$ 修正，直接由 (48.5) 有 $\Gamma_2\ge K\Gamma$，即 $CD(K,\infty)$。

在 (48.7) 中同时取等，须满足 $\nabla^2u=(a/n)g$ 以及 $a/n=-b/(N-n)$。特别在临界点 $\nabla u=0$，若上述等号条件成立，则 $a=b=0$。以下将应用该条件排除加权谱界的等号。

## 48.4　加权 Lichnerowicz 特征值估计

紧流形上的加权算子 $-L$ 是光滑对称椭圆算子。由标准谱定理，其谱离散且非负，光滑特征函数可组成 $L^2(\mu)$ 的正交基；由连通性知零空间恰为常数函数。记第一正特征值为 $\lambda_1$。

**定理 48.2（加权 Lichnerowicz 不等式）。** 若 $K>0$，$\operatorname{Ric}_f^N\ge Kg$，$N>n$ 有限，则

$$
 \boxed{\lambda_1\ge\frac{N}{N-1}K.}
 \tag{48.9}
$$

若只假设 $\operatorname{Ric}_f\ge Kg$，则 $\lambda_1\ge K$。在紧流形上，后一个界严格；有限 $N>n$ 的上述界也严格。无权 $f$ 常值的 $N=n$ 情形则允许等号。

**证明。** 根据 (48.2)，$\int L\Gamma(u)\,d\mu=0$ 且
$-\int\Gamma(u,Lu)\,d\mu=\int(Lu)^2\,d\mu$。把 (48.8) 积分得

$$
 (1-1/N)\int(Lu)^2\,d\mu\ge K\int\Gamma(u)\,d\mu .
 \tag{48.10}
$$

取非零特征函数 $-Lu=\lambda_1 u$，由 (48.2) 得 $\int_M\Gamma(u)\,d\mu=\lambda_1\int_M u^2\,d\mu$。代入并约去正数 $\lambda_1\int u^2$ 即得 (48.9)。在无穷有效维数情形，去掉 $1/N$ 项后同理。

若有限 $N>n$ 时取等，曲率比较的缺口以及 (48.7) 的两项缺口均连续非负，它们之和的积分为零，故各项处处为零。特征函数积分为零（积分特征方程即可），因此有一个正最大值；在该处 $\nabla u=0$，等号条件强制 $\Delta u=0$，但 $Lu=\Delta u=-\lambda_1u<0$，矛盾。无穷有效维数的等号情形则由 (48.5) 的非负缺口及积分等号知 $\nabla^2u\equiv0$，取迹有 $\Delta u=0$，在紧连通流形上 $u$ 常值，同样矛盾。证毕。

在 $f$ 常值时使用通常的迹不等式 $|\nabla^2u|^2\ge(\Delta u)^2/n$ 即可给 $N=n$ 的结论。单位圆球 $S^n$ 上 $\operatorname{Ric}=(n-1)g$，环境坐标函数限制到球上满足 $\Delta u=-nu$，例如沿单位速度大圆的二次导数是 $-u$，故 Hessian 为 $-ug$，取迹得到该特征值。结合上述估计，第一特征值为 $n$，正好取等。

## 48.5　加权 Poincaré 不等式及孤子应用

对光滑函数 $u$，写 $\bar u=\int u\,d\mu$。函数 $u-\bar u$ 与常数正交，由第一正特征值的 Rayleigh 商变分原理及 (48.2) 可得，

$$
 \int(u-\bar u)^2\,d\mu
       \le\lambda_1^{-1}\int|\nabla u|^2\,d\mu.
 \tag{48.11}
$$

因此在 $K>0$ 且 $\operatorname{Ric}_f\ge Kg$ 时，Poincaré 常数的上界为 $1/K$，有限有效维数 $N$ 条件下可改进为 $(N-1)/(NK)$。第四十四章中的梯度收缩孤子满足 $\operatorname{Ric}+\nabla^2 f=\lambda g$，故其势函数使固定度量的加权 Ricci 张量为度量的正常数倍；由此可在原 Ricci 张量不一定正定时仍得到上述加权估计。非紧模型需要额外的积分、定义域与谱条件，不能直接应用此处的紧流形谱定理。

## 习题

<div data-mb-exercise="ch48-ex01">

**练习 48.1。** 从乘积散度直接推出 $\int Lu\,d\mu=0$，并证明满足 $Lu=0$ 的光滑函数在紧连通流形上是常数。

</div>

<div data-mb-exercise="ch48-ex02">

**练习 48.2。** 给定 $n=3,N=5$，以 $a=6,b=-4$ 核对 (48.7) 的第二个不等式取等；若 $b=4$ 又如何？

</div>

<div data-mb-exercise="ch48-ex03">

**练习 48.3。** 无权半径 $r$ 的圆球 $S^n(r)$ 有 $\operatorname{Ric}=(n-1)r^{-2}g$。通过 Lichnerowicz 界及坐标函数 Hessian 求其第一正特征值。

</div>

<div data-mb-exercise="ch48-ex04">

**练习 48.4。** 若 $n=2,N=4,K=3$，写出 (48.9) 和相应 Poincaré 常数上界。与仅知 $\operatorname{Ric}_f\ge3g$ 的估计比较。

</div>

<div data-mb-exercise="ch48-ex05">

**练习 48.5。** 在 Euclidean 空间中取 $f(x)=K\|x\|^2/2$，$K>0$，计算 $Lx_i,\operatorname{Ric}_f$ 和 $\Gamma_2(x_i)$。解释为什么它不与紧流形的严格谱界矛盾。

</div>

[查看本章题解](SOLUTIONS.md#第四十八章)
