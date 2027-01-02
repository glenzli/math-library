# 第四十一章　加权 Hardy 平均的算子范数及端点估计

在半直线上，Hardy 算子将 $f$ 映为从 $0$ 到当前位置的平均值。本章研究该算子在幂权 $x^\beta$ 对应的 Lebesgue 空间中的有界性。幂权指数决定其有界范围；在有界情形，利用尺度变换和截断幂函数可确定精确算子范数，并证明该范数不由非零输入达到。最后讨论无权端点的弱型估计。

## 41.1 加权 Hardy 不等式与精确常数

设 $1<p<\infty$、$\beta\in\mathbb R$。记
$$
 \|f\|_{p,\beta}=\left(\int_0^\infty |f(x)|^p x^\beta\,dx\right)^{1/p},
 \qquad Hf(x)=\frac1x\int_0^x f(y)\,dy .
$$
在尚未证明原点附近的可积性时，先对非负函数允许扩展实值。若 $\beta<p-1$，由 Hölder 不等式，
$$
 \int_0^x |f(y)|\,dy\le
 \left(\int_0^x |f(y)|^p y^\beta\,dy\right)^{1/p}
 \left(\int_0^x y^{-\beta/(p-1)}\,dy\right)^{1-1/p}<\infty ,
 \tag{41.1}
$$
故任意加权 $L^p$ 函数的平均在每个 $x>0$ 都有定义。下文由尺度变换再次得到同一指数条件。

**定理 41.1（精确加权范数）。** 算子 $H$ 在 $L^p((0,\infty),x^\beta dx)$ 上有界，当且仅当 $\beta<p-1$。有界时
$$
 \|H\|=\frac{p}{p-1-\beta}.
 \tag{41.2}
$$

**证明。** 令 $\gamma=(\beta+1)/p$。对 $t>0$，换元可得 $\|f(t\,\cdot)\|_{p,\beta}=t^{-\gamma}\|f\|_{p,\beta}$。将 $Hf(x)$ 表示为 $\int_0^1 f(tx)\,dt$，再用积分形式的 Minkowski 不等式，得到
$$
 \|Hf\|_{p,\beta}\le \int_0^1 t^{-\gamma}\,dt\,\|f\|_{p,\beta}
 =\frac1{1-\gamma}\|f\|_{p,\beta}\qquad (\gamma<1).
$$
若 $\beta\ge p-1$，取 $f=\mathbf1_{[1,2]}$，它的输入范数有限，而对 $x>2$ 有 $Hf(x)=1/x$，其 $p$ 次加权积分的尾部为 $\int_2^\infty x^{\beta-p}\,dx=\infty$。因此有界性条件必须为严格不等式。

再设 $\gamma<1$，取 $f_R(x)=x^{-\gamma}\mathbf1_{[1,R]}(x)$，$R>1$。由 $p\gamma=\beta+1$ 得 $\|f_R\|_{p,\beta}^p=\log R$。对 $1\le x\le R$，
$$
 Hf_R(x)=\frac{x^{-\gamma}}{1-\gamma}\left(1-x^{-(1-\gamma)}\right).
$$
固定 $A>1$，对 $A\le x\le R$ 用括号内的下界 $1-A^{-(1-\gamma)}$，得到
$$
 \frac{\|Hf_R\|_{p,\beta}}{\|f_R\|_{p,\beta}}
 \ge \frac{1-A^{-(1-\gamma)}}{1-\gamma}
         \left(\frac{\log(R/A)}{\log R}\right)^{1/p}.
$$
先令 $R\to\infty$，再令 $A\to\infty$，得到与上界相同的常数。

测试函数采用幂律 $x^{-\gamma}$，是因为它把加权 $p$ 次积分恰好变成 $\int dx/x$。于是固定端点区间对总对数积分的相对贡献趋于零。即使 $\beta<-1$，权重在 $0$ 附近不可积，截断测试函数仍属于所述空间；本定理的条件只有上界 $\beta<p-1$，没有额外的下界。

## 41.2 算子范数不由非零函数达到

**命题 41.2（范数不由非零输入达到）。** 若 $\beta<p-1$，对每个非零的 $f\in L^p((0,\infty),x^\beta dx)$，有
$$
 \|Hf\|_{p,\beta}<\frac{p}{p-1-\beta}\|f\|_{p,\beta}.
 \tag{41.3}
$$

**证明。** 若存在使算子范数取等的实值或复值函数 $f$，由 $|Hf|\le H|f|$ 和定理 41.1，$|f|$ 也取等，因此只需讨论非负 $f$。令 $F(x)=\int_0^x f(t)\,dt$，$q=p-1-\beta>0$。在任意 $[a,b]\subset(0,\infty)$ 上对 $F(x)^p x^{-q-1}$ 分部积分，并使用 $F'=f$ 几乎处处，得到
$$
 \int_a^b (Hf(x))^p x^\beta\,dx
 =-\frac{[F(x)^p x^{-q}]_a^b}{q}
   +\frac{p}{q}\int_a^b (Hf(x))^{p-1} f(x)x^\beta\,dx .
$$
由式（41.1），$F(x)/x^{q/p}$ 在 $x\downarrow0$ 时趋于零。为证明无穷远处边界项趋于零，将 $F(x)$ 分成 $F(A)$ 和 $\int_A^x f$。第一项除以 $x^{q/p}$ 后趋零；第二项用式（41.1）同样的 Hölder 估计，从 $A$ 起的加权 $L^p$ 尾范数与一个独立于 $x$ 的常数之积即可控制该比值。令 $A\to\infty$，即得 $F(x)/x^{q/p}$ 在无穷远也趋零。两端边界项都消失，于是
$$
 \|Hf\|_{p,\beta}^{p}
 =\frac{p}{q}\int_0^\infty (Hf)^{p-1} f\,x^\beta dx
 \le\frac{p}{q}\|Hf\|_{p,\beta}^{p-1}\|f\|_{p,\beta}.
 \tag{41.4}
$$
积分有限来自定理 41.1 与 Hölder 不等式。若达到范数，非零的 $f$ 必在最后一个 Hölder 不等式中取等，因此 $f=(q/p)Hf$ 几乎处处，其中系数由两边范数之比确定。这又等价于 $F'=(q/p)F/x$。在有限闭子区间上，$x^{-q/p}F(x)$ 绝对连续且导数几乎处处为零，所以它在 $(0,\infty)$ 上恒等于一个常数。于是 $f$ 是 $x^{q/p-1}=x^{-\gamma}$ 的常数倍。非零的这个幂律不属于加权 $L^p$，因为其范数的幂等于某个正的常数乘以 $\int_0^\infty dx/x$。矛盾。

## 41.3 无权 L¹ 端点的弱型估计

当 $p=1,\beta=0$ 时，定理 41.1 的常数公式不适用。事实上，取 $f=\mathbf1_{(0,1)}$，则 $Hf$ 在 $(1,\infty)$ 上等于 $1/x$，故一般不存在强 $L^1$ 型估计。但若 $f\in L^1$，则 $|Hf(x)|\le\|f\|_1/x$，从而对每个 $\lambda>0$，有
$$
 \lambda\,\big|\{x>0:|Hf(x)|>\lambda\}\big|\le\|f\|_1 .
$$
仍取上述指标函数，对 $0<\lambda<1$，超水平集的长度恰为 $1/\lambda$，所以常数 $1$ 取到。超水平集测度的 $1/\lambda$ 上界不足以推出强型估计；同一例子既证明弱型常数的锐性，又否定强型估计。

## 习题

<div data-mb-exercise="ch41-ex01">

**41.1** 在无权 $L^2$ 上，取 $f_R(x)=x^{-1/2}\mathbf1_{[1,R]}(x)$。分别在 $[1,R]$ 与 $(R,\infty)$ 计算 $Hf_R$，再直接计算范数之比并取极限。

</div>

<div data-mb-exercise="ch41-ex02">

**41.2** 取 $p=3,\beta=1$，令 $f=\mathbf1_{(0,1)}$。求 $\|Hf\|_{3,1}/\|f\|_{3,1}$，并与对应的最优算子范数比较。

</div>

<div data-mb-exercise="ch41-ex03">

**41.3** 在 $p=2,\beta=1$ 的临界权下，令 $f=\mathbf1_{[1,2]}$。对 $R>2$，求 $\int_2^R |Hf(x)|^2x\,dx$；说明为什么仅将输出限制在有限区间并不能给出全半直线的一致范数估计。

</div>

<div data-mb-exercise="ch41-ex04">

**41.4** 令 $p=2,\beta=-2$、$f=\mathbf1_{[1,\infty)}$。计算输入和输出的加权范数，并核对该比值是否达到最优常数。特别说明原点附近的权重不可积是否影响该输入属于所述空间。

</div>

<div data-mb-exercise="ch41-ex05">

**41.5** 在无权端点，取 $f=\mathbf1_{[a,b]}$，$0<a<b$。求每个 $\lambda>0$ 的 $\{Hf>\lambda\}$ 的长度，并求 $\sup_{\lambda>0}\lambda\,|\{Hf>\lambda\}|$。当 $a>0$ 时，这个上确界能在某个 $\lambda>0$ 处取到吗？

</div>

[本章习题解答](SOLUTIONS.md#第四十一章)
