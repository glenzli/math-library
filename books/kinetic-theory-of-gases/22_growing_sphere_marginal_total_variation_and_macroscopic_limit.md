# 第二十二章　能量球面的增长维边际及高斯近似的比例极限

第十九章证明了高维均匀能量球面投影到固定数目的坐标时趋近独立高斯，但它没有回答坐标数也在增长的情形。如果同时观察全部坐标，那么总平方和固定的球面和具有随机总能量的高斯分布在总变差上始终完全可区分。问题因此不只是维数是否很大，还要看观察到的坐标占全部坐标的多少。本章直接比较两个径向密度，建立明确的有限维总变差上界，并求出观察比例保持为正时的非零极限。

## 22.1 似然比只依赖平方半径

沿用 $\sigma_N$ 为半径 $\sqrt N$ 的均匀球面概率测度，$1\le k<N$。记 $P_{N,k}$ 为前 $k$ 个坐标的分布，$Q_k$ 为 $\mathcal N(0,\operatorname{Id}_k)$。总变差距离使用

$$
d_{\rm TV}(P,Q)=\sup_A|P(A)-Q(A)|=\tfrac12\int|f-g|
$$

的约定，其中后一式适用于两者有 Lebesgue 密度的情形。这是概率差的量，不是二者在某种联动构造下的平均欧氏距离。

设

$$
n=N/2,\quad m=k/2,\quad b=n-m,\quad t=|x|^2/2.
$$

根据第十九章的精确投影密度，似然比 $\Lambda(t)=dP_{N,k}/dQ_k(x)$ 可写成

$$
\Lambda(t)=\frac{\Gamma(n)}{\Gamma(b)n^m}\,
e^t(1-t/n)^{b-1}\quad(0\le t<n),
$$

当 $t\ge n$ 时令 $\Lambda=0$，边界值不影响积分。这里密度比的归一常数包括所有维数依赖，不能只比较指数项。

令 $T=|X|^2/2$，$X\sim Q_k$，则 $T$ 服从形状为 $m$、尺度为一的 Gamma 分布，其均值、方差都是 $m$。由于似然比只依赖 $T$，

$$
d_{\rm TV}(P_{N,k},Q_k)=\mathbb E_{Q_k}(1-\Lambda(T))_+.
$$

理由是两个概率密度积分相同，故 $\frac12\int|f-g|=\int(g-f)_+$。在这一步中，方向变量被精确消去；无需额外进行方向近似。

## 22.2 随观察维数增长的总变差上界

假设 $N-k>2$，即 $b>1$。似然比的对数导数为

$$
\frac{d}{dt}\log\Lambda(t)=1-\frac{b-1}{n-t}.
$$

它在 $t_*=m+1<n$ 处由正变负，所以 $\Lambda$ 的最大值记为 $M_{N,k}=\Lambda(t_*)$。

**定理 22.1（有限维定量高斯近似）。** 当 $1\le k<N-2$，

$$
d_{\rm TV}(P_{N,k},Q_k)
\le 1-\sqrt{\frac{N-k}{N}}\exp\left(-\frac{13}{6(N-k)}\right).
$$

特别地，若 $k=o(N)$，则总变差为 $O((k+1)/N)$，趋于零。

**证明。** 在此明确使用带余项的标准 Stirling 公式，实数 $u>0$ 上有

$$
\log\Gamma(u)=(u-\tfrac12)\log u-u+\tfrac12\log(2\pi)+\varepsilon(u),
\qquad 0<\varepsilon(u)<\frac1{12u}.
$$

在对数最大值处代入似然比与 $n=m+b$，简化得到

$$
\log M_{N,k}
=\tfrac12\log(n/b)+1+(b-1)\log(1-1/b)
+\varepsilon(n)-\varepsilon(b).
$$

利用 $\log(1-z)\le-z$（$0<z<1$），中间两项之和至多为 $1/b$。而 Stirling 余项之差不超过 $1/(12n)\le1/(12b)$，故

$$
\log M_{N,k}\le\tfrac12\log(n/b)+\frac{13}{12b}.
$$

两密度积分均为一，所以 $M_{N,k}\ge1$。从 $f\le M_{N,k}g$ 得 $\min(f,g)\ge f/M_{N,k}$，积分给
$d_{\rm TV}=1-\int\min(f,g)\le1-M_{N,k}^{-1}$，代入估计即得显式界。最后当 $k=o(N)$ 时，利用 $\sqrt{1-k/N}=1-O(k/N)$ 和 $e^{-13/(6(N-k))}=1-O(1/N)$，得到所述量级。$\square$

对于固定 $k$，这给出了第十九章总变差收敛的速度级别；更重要的是，它允许 $k$ 比任何固定数都大。例如 $k=\lfloor\sqrt N\rfloor$、甚至 $k=\lfloor N/\log N\rfloor$，总变差仍然趋于零。

## 22.3 宏观观察比例产生不同的波动尺度

假设 $k/N\to\alpha\in(0,1)$，令 $\lambda=1-\alpha$。此时 $m,b$ 都趋向无穷。定义高斯半径的标准化变量

$$
Z_N=\frac{T-m}{\sqrt m}.
$$

因为 $T$ 是 $k$ 个独立标准高斯平方的和的一半，由普通独立同分布中心极限定理，$Z_N$ 依分布趋于标准正态 $Z$。

**定理 22.2（固定比例投影的总变差极限）。** 当 $k/N\to\alpha\in(0,1)$ 时，

$$
d_{\rm TV}(P_{N,k},Q_k)\longrightarrow
d_{\rm TV}\big(\mathcal N(0,\lambda),\mathcal N(0,1)\big).
$$

这里右侧两个分布是一维正态，$\lambda$ 为方差。特别地，这个极限严格为正。

**证明。** 上一节的对数最大值精确表达式表明

$$
\log M_{N,k}\longrightarrow -\tfrac12\log\lambda,
$$

因为 $(b-1)\log(1-1/b)\to-1$，且 Stirling 余项趋零。对 $t$ 在最大点 $t_*=m+1$ 附近，记 $v=t-t_*$，则精确地

$$
\log\Lambda(t)-\log M_{N,k}
=v+(b-1)\log\left(1-\frac{v}{b-1}\right).
$$

当 $t=T$ 时，$v=\sqrt m Z_N-1$。在任何固定界 $|Z_N|\le K$ 上，有 $v=O_K(\sqrt m)$，且 $b$ 与 $m$ 同阶，故对数可 Taylor 展开：

$$
\log\Lambda(T)=\log M_{N,k}-\frac{v^2}{2(b-1)}
+O_K(m^{3/2}/b^2).
$$

该余项一致趋零，$T<n$ 也对充分大的 $N$ 成立。又 $m/(b-1)\to\alpha/\lambda$，所以在 $|Z_N|\le K$ 上

$$
\Lambda(T)-\lambda^{-1/2}
\exp\left(-\frac{\alpha Z_N^2}{2\lambda}\right)\to0
$$

一致成立。由 $Z_N$ 的中心极限定理，它的分布是一族紧概率分布；令 $K$ 任意增大，得到上述差在高斯概率下依概率趋零。从而 $\Lambda(T)$ 依分布趋于

$$
L(Z)=\lambda^{-1/2}\exp\left(-\frac{\alpha}{2\lambda}Z^2\right).
$$

函数 $s\mapsto(1-s)_+$ 在非负实数上连续且有界，可在负半轴截断为一以得到全实轴的有界连续函数。将依分布收敛代入其期望，便得

$$
\lim d_{\rm TV}(P_{N,k},Q_k)=\mathbb E(1-L(Z))_+.
$$

而 $L(z)$ 恰是 $\mathcal N(0,\lambda)$ 相对于标准正态的一维密度比，由总变差恒等式即得结论。$\square$

这个极限可以进一步求出显式值。设标准正态分布函数为 $\Phi$。两种密度交于 $|z|=z_\lambda$，其中

$$
z_\lambda=\sqrt{\frac{-\lambda\log\lambda}{1-\lambda}}.
$$

在 $|z|<z_\lambda$ 上，较小方差的密度更大。因此

$$
d_{\rm TV}\big(\mathcal N(0,\lambda),\mathcal N(0,1)\big)
=2\left[\Phi(z_\lambda/\sqrt\lambda)-\Phi(z_\lambda)\right].
$$

局部高斯极限本身并没有失效，真正发生改变的是整个宏观子块能量的波动方差。

## 22.4 接近观察全部坐标时的完全分离

若 $k/N\to1$，而仍有 $k<N$，考虑同一个标准化变量 $Z_N=(T-m)/\sqrt m$，不过这一次 $T$ 可以在任意一侧分布下取样。球面下，$T/n$ 服从 $\operatorname{Beta}(m,b)$，由 Beta 矩公式

$$
\mathbb E_P T=m,\qquad
\operatorname{Var}_P(T)=\frac{mb}{n+1}.
$$

故 $\operatorname{Var}_P(Z_N)=b/(n+1)\to0$。对每个固定 $\delta>0$，事件 $|Z_N|\le\delta$ 在球面边际下概率趋于一；在高斯下由中心极限定理概率趋于 $2\Phi(\delta)-1$。总变差至少为两者事件概率差之绝对值，因此

$$
\liminf d_{\rm TV}(P_{N,k},Q_k)\ge 2(1-\Phi(\delta)).
$$

令 $\delta\downarrow0$，右端趋于一。由于总变差不超过一，其极限为一。当 $k=N$ 时两测度本来就是奇异的，总变差直接等于一。这说明从小比例、固定宏观比例到接近全部坐标，存在完整的三个极限区域。

## 习题

<div data-mb-exercise="ch22-ex01">

对 $N=1000,k=20$，利用定理22.1 给出一个显式总变差上界（不必求小数）。说明似然比最大值所对应的平方半径是多少。

</div>

<div data-mb-exercise="ch22-ex02">

取 $k=\lfloor N^{3/4}\rfloor$，由有限维上界推出总变差的一个趋零速度；如果把观察维数换成 $\lfloor N/2\rfloor$，为什么不能再用同一个结论宣称趋于零？

</div>

<div data-mb-exercise="ch22-ex03">

在第22.3节的定理中取 $\alpha=1/2$。求两个极限一维正态密度的交点，并给出总变差极限的精确表达式。

</div>

<div data-mb-exercise="ch22-ex04">

由 Beta 函数积分证明球面下的 $T$ 的均值与方差公式，并应用到 $k=N-\lfloor\sqrt N\rfloor$ 的情形，给出标准化变量的方差量级。

</div>

<div data-mb-exercise="ch22-ex05">

证明总变差公式 $d_{\rm TV}(P,Q)=1-\int\min(f,g)$。设 $f\le Mg$ 且 $M\ge1$，证明 $d_{\rm TV}\le1-1/M$；构造一个定义于 $[0,1]$ 上的概率密度对达到等号，说明此抽象上界本身不能改进。

</div>
