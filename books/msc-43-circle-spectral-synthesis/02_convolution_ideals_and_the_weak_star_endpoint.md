# 第二章　卷积所能生成的函数与端点限制

平移平均可以提取一个频率，卷积则允许同时给各次平移加上不同的权重。于是从一条波形出发，所有与它卷积得到的函数，应当同它的平移闭张成有紧密关系。这个关系需要区分两件事，一件是用一个卷积核精确得到目标，另一件是在指定范数下不断逼近目标。若再改用 $L^\infty$ 范数，某些有跳跃的目标连三角多项式一致逼近也做不到，但换成弱星极限后又可由频率恢复。

## 2.1 闭卷积理想的频率分类

沿用[第一章](01_translation_invariance_and_norm_synthesis.md)的归一化测度、平移及频率，令 $X=L^1(\mathbb T)$。定义

$$
(g*f)(t)=\int_{\mathbb T} g(s)f(t-s)\,d\mu(s)\qquad(f,g\in X).
$$

Tonelli 给出 $\|g*f\|_1\le\|g\|_1\|f\|_1$，换元给出交换性，Fubini 和加法的结合律给卷积结合，并给出 $\widehat{g*f}(n)=\widehat g(n)\widehat f(n)$。称闭复线性子空间 $I\subseteq X$ 为闭卷积理想，若 $g*f\in I$ 对每个 $f\in I$、$g\in X$ 成立。

**命题 2.1（两种闭空间等价）。** $I$ 是闭卷积理想，当且仅当 $I$ 是范数闭的平移不变复线性子空间。特别地，它恰能写成第一章的 $\mathcal S_{L^1}(E)$，其中 $E$ 为某个整数频率集。

**证明。** 设 $I$ 是范数闭且平移不变。给定 $f\in I$ 和 $g\in L^1$，将参数区间分为有限个小区间 $A_j$，各取点 $s_j$，考虑有限和

$$
v=\sum_j\left(\int_{A_j}g(s)\,d\mu(s)\right)T_{-s_j}f\in I.
$$

由 Tonelli 和范数三角不等式，有 $\|g*f-v\|_1\le\sum_j\int_{A_j}|g(s)|\|T_{-s}f-T_{-s_j}f\|_1\,d\mu(s)$。对固定 $f$，平移参数范数连续，于紧圆周上一致连续。分割变细时右边趋于零，故 $g*f$ 在 $I$ 中。

反过来，若 $I$ 为闭理想，则 $T_b(\sigma_N f)=(T_b F_N)*f$ 在 $I$ 中，其中 $F_N$ 是第一章的 Fejér 核，等式由变量换元得出。由于 $\sigma_N f\to f$ 在 $L^1$ 中成立且 $T_b$ 等距，可知 $T_b f\in I$。再应用定理 1.2 即得分类。$\square$

**推论 2.2（单个函数生成的闭理想）。** 令 $E_f=\{n:\widehat f(n)\ne0\}$。则 $\{h*f:h\in L^1\}$ 的范数闭包等于 $\mathcal S_{L^1}(E_f)$。

**证明。** 乘积公式使每个 $h*f$ 的频率落在 $E_f$，右边闭，故得到包含。反过来对 $n\in E_f$，取 $h=e_n/\widehat f(n)$，便有 $h*f=e_n$，这可直接从积分定义算出。由线性和定理 1.2，所有 $\mathcal S_{L^1}(E_f)$ 中的函数都在闭包里。$\square$

例如取 $f(t)=\sum_{n\ge1}4^{-n}e_n(t)$、$g(t)=\sum_{n\ge1}2^{-n}e_n(t)$，两级数一致收敛，且频率集都是正整数。于是 $g$ 属于 $f$ 所生成的闭理想。若有 $g=h*f$，则对每个 $n\ge1$ 都须有 $\widehat h(n)=2^n$。每个 $h\in L^1$ 的系数却满足 $|\widehat h(n)|\le\|h\|_1$。这给出卷积值域可以严格小于其闭包的例子。

## 2.2 在本性上确界下，频率会漏掉什么

现在取 $X=L^\infty(\mathbb T)$，用本性上确界范数。连续函数的最大模等于它的本性上确界，因为连续函数在任一非空开弧内有正测度的邻域。因此 $C(\mathbb T)$ 等距嵌入 $L^\infty$。若其中一列函数在 $L^\infty$ 中收敛，它们的差在两范数下相等，所以也在一致范数下收敛到某个连续函数。由此 $C(\mathbb T)$ 是 $L^\infty$ 中的范数闭平移不变子空间。

这个子空间包含所有 $e_n$。$L^\infty$ 的全部频率也正是 $\mathbb Z$，可是它还包含一些没有连续代表的函数。例如半圆的指示函数在端点两侧分别恒为零和一。若有连续代表，它在两个开半圆上必须分别处处等于零和一，否则由连续性，差别会在某个正测度的开集上出现。在两半圆的公共边界，这两个单侧值无法同时满足连续性。所以范数闭平移不变空间在 $L^\infty$ 中仍可能共享同一频率集。

## 2.3 用弱星闭包恢复频率分类

在 $L^\infty,L^1$ 间用配对 $\langle f,g\rangle=\int fg\,d\mu$。弱星收敛指对每个 $g\in L^1$ 的这些配对都收敛。

**定理 2.3（弱星谱综合）。** $L^\infty$ 中每个弱星闭的平移不变复线性子空间 $V$ 都可唯一写成

$$
V=\{f\in L^\infty:\widehat f(n)=0\text{ 对所有 }n\notin E\}
=\overline{\operatorname{span}}^{\,w^*}\{e_n:n\in E\},
$$

其中 $E=\{n:\text{某个 }f\in V\text{ 有 }\widehat f(n)\ne0\}$。

**证明。** 对每个 $f\in L^\infty$ 和 $g\in L^1$，$\int(T_s f)g\,d\mu=\int f(T_{-s}g)\,d\mu$。由 $L^1$ 的范数平移连续性，右边随 $s$ 连续。因此引理 1.1 的有限平移和，在每个 $L^1$ 测试下都趋于相应的标量积分。Fubini 和变量替换，或直接先计算 $f$ 在某一频率上的平均，给出该积分等于 $\langle\widehat f(n)e_n,g\rangle$。于是这些有限和弱星趋于 $\widehat f(n)e_n$。若 $f\in V$，弱星闭性就给出 $e_n\in V$ 对每个 $\widehat f(n)\ne0$ 成立。

对任意 $f\in L^\infty$，定义 $\sigma_N f=F_N*f$，它仍是有限 Fourier 和。因为 $F_N$ 是偶函数，

$$
\int(\sigma_N f)g\,d\mu=\int f(\sigma_N g)\,d\mu .
$$

第一章给 $\|\sigma_N g-g\|_1\to0$，所以 $\sigma_N f$ 弱星趋于 $f$。若 $f$ 的频率落在 $E$ 内，所有 $\sigma_N f$ 就由 $E$ 中的频率组成，故属于 $V$，其弱星极限 $f$ 也属于 $V$。反向包含由 $E$ 的定义得出。每个 Fourier 系数是弱星连续的配对，所以频率在 $E$ 的空间弱星闭，这也给出了等式右边的弱星闭包。最后由各 $e_n$ 的系数可知 $E$ 唯一。$\square$

## 习题

<div data-mb-exercise="circle-synthesis-02-01">

**2.1** 取 $f(t)=1+\cos t$。写出它的闭卷积理想，并给出某个 $h$ 使 $h*f=\sin t$。判断 $\cos(2t)$ 是否在该闭理想中。

</div>

<div data-mb-exercise="circle-synthesis-02-02">

**2.2** 令 $f(t)=\sum_{n\ge1}4^{-n}e^{int}$、$g(t)=\sum_{n\ge1}(-1)^n4^{-n}e^{int}$。证明 $g$ 在 $f$ 的闭卷积理想中，却不能写成 $h*f$（$h\in L^1$）。提示先用三角多项式逼近证明 $L^1$ 函数的 Fourier 系数趋于零。

</div>

<div data-mb-exercise="circle-synthesis-02-03">

**2.3** 记 $f=\mathbf1_{[0,\pi)}$ 为半圆的指示函数。证明 $f$ 到 $C(\mathbb T)$ 的 $L^\infty$ 距离等于 $1/2$。

</div>

<div data-mb-exercise="circle-synthesis-02-04">

**2.4** 计算上题 $f$ 的全部 Fourier 系数，并说明在 $L^\infty$ 的弱星拓扑中，可以用哪些频率的三角多项式逼近它。

</div>

<div data-mb-exercise="circle-synthesis-02-05">

**2.5** 设 $V$ 为所有偶频率指数 $e_{2k}$ 在 $L^\infty$ 中的弱星闭张成。证明 $V$ 正好由满足 $f(t+\pi)=f(t)$ 几乎处处的 $L^\infty$ 函数组成。

</div>
