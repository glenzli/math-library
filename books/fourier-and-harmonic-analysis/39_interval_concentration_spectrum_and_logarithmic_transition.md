# 第三十九章　区间集中算子的谱：迹给规模，迹差给过渡层

上一章只用区域长度就控制了两次投影的合成。若位置和频率区域都是区间，还可以进一步问：究竟有多少彼此正交的方向，在经过频率限制后仍能保留接近全部的能量？一个正紧算子把这个问题变成特征值计数。本章计算其迹，并证明从接近 $1$ 到接近 $0$ 的特征值只占一个对数大小的过渡层。

## 39.1 从两次限制到正的集中算子

设 $E,F$ 是正长度的有界区间。由平移、调制可把它们的中心移到原点；下面设 $|E|=L$、$|F|=W$，并令 $d=LW$。在 $L^2(E)$ 上，将函数零延拓到实线，取
$$
 C=T_{F,E}^*T_{F,E}.
$$
由 [双限制的定义](38_fourier_support_concentration_and_two_projection_bounds.md)，$\langle Cg,g\rangle=\|\mathbf1_F\widehat g\|_2^2$，所以 $0\le C\le I$。由于 $T_{F,E}$ 是 Hilbert–Schmidt，$C$ 是正紧算子，且是迹类。记非零特征值按重数递减排列为 $\lambda_1\ge\lambda_2\ge\cdots>0$，必要时在有限列后补零。由 Hilbert–Schmidt 范数与迹的关系，
$$
 \sum_j\lambda_j=\operatorname{tr}(C)=\|T_{F,E}\|_{\mathrm{HS}}^2=d.
 \tag{39.1}
$$
并且 $\lambda_1=\|C\|<1$。否则紧性和正性会给一个单位向量 $g$ 满足 $\langle Cg,g\rangle=1$，其 Fourier 变换就完全留在 $F$；这与上一章有界支撑情形的结论矛盾。因而“很接近 $1$”和“恰好为 $1$”必须区分。

直接交换有限区间的积分，$C$ 的核为 $k(x-y)$，其中
$$
 k(t)=\int_{-W/2}^{W/2} e^{2\pi it\xi}\,d\xi
 =\begin{cases}
   \sin(\pi Wt)/(\pi t),&t\ne0,\\
   W,&t=0.
 \end{cases}
 \tag{39.2}
$$
要研究全部特征值是否靠近两个端点，只知道它们的和是不够的，还须同时测量平方和。

## 39.2 迹差恰是从位置区间边界漏出去的量

**命题 39.1（迹差公式）。** 定义 $D=\operatorname{tr}(C-C^2)=\sum_j\lambda_j(1-\lambda_j)$。则
$$
 D=\int_E\int_{\mathbb R\setminus E}|k(x-y)|^2\,dy\,dx
   =\frac{2}{\pi^2}\int_0^\infty\min(u,d)\frac{\sin^2(\pi u)}{u^2}\,du.
 \tag{39.3}
$$

**证明。** 由 Plancherel，$\int_\mathbb R |k(t)|^2dt=W$，所以 $\int_{E\times\mathbb R}|k(x-y)|^2dx\,dy=LW$。另一方面由核的 Hilbert–Schmidt 公式和 $C$ 自伴，
$$
 \operatorname{tr}(C^2)=\sum_j\lambda_j^2
 =\|C\|_{\mathrm{HS}}^2=\int_E\int_E|k(x-y)|^2\,dy\,dx.
$$
与式（39.1）相减得到第一式。设 $t=x-y$，固定 $t$ 时，$x$ 落在 $E$ 而 $x-t$ 落在 $E$ 外的长度为 $L-|E\cap(E+t)|=\min(|t|,L)$。代入式（39.2），用对称性将积分化到正半轴，再令 $u=Wt$，便得到第二式。

**定理 39.2（对数大小的过渡量）。** 当 $d=LW\to\infty$，
$$
 D=\frac1{\pi^2}\log d+O(1).
 \tag{39.4}
$$
因此对固定 $0<\rho<1/2$，落在 $[\rho,1-\rho]$ 内的特征值个数按重数计至多为 $D/(\rho(1-\rho))=O_\rho(\log d)$。对固定 $0<\theta<1$，令 $N_\theta=\#\{j:\lambda_j\ge\theta\}$，则
$$
 |N_\theta-d|\le
 \max\bigl\{\theta^{-1},(1-\theta)^{-1}\bigr\}D.
 \tag{39.5}
$$

**证明。** 设 $d\ge1$，将式（39.3）的积分切成 $(0,1)$、$[1,d]$、$(d,\infty)$。第一段用 $\sin^2(\pi u)\le\pi^2 u^2$，第三段用 $\sin^2(\pi u)\le1$，二者贡献都有固定上界。中段为
$$
 \int_1^d\frac{\sin^2(\pi u)}u\,du
 =\frac12\log d-\frac12\int_1^d\frac{\cos(2\pi u)}u\,du.
$$
余弦积分用分部积分（原函数 $\sin(2\pi u)/(2\pi)$ 有界，$u^{-2}$ 可积）得出与 $d$ 无关的界。乘回 $2/\pi^2$ 得到式（39.4）。

若 $\lambda_j\in[\rho,1-\rho]$，它在 $D$ 中的贡献至少为 $\rho(1-\rho)$，即可得第一项计数界。对 $N_\theta$，由于 $\sum_j\lambda_j=d<\infty$，达到阈值的项只有有限个。将个数与和相减并取绝对值，
$$
 |N_\theta-d|\le
 \sum_{\lambda_j\ge\theta}(1-\lambda_j)+\sum_{\lambda_j<\theta}\lambda_j .
$$
第一部分的每项由 $\lambda_j(1-\lambda_j)/\theta$ 控制，第二部分由 $\lambda_j(1-\lambda_j)/(1-\theta)$ 控制。两部分互不重复，故取乘数的最大值即得式（39.5）。

这里“过渡层小”指只有 $O(\log d)$ 个特征值能落在固定的中间带内，而不是说每个特征值都同时以这个速率趋向某个端点。迹 $d$ 决定接近全保留的方向数量的主项；两边区间有锐利边界，所以过渡量还留下一个可见的对数。

## 习题

<div data-mb-exercise="ch39-ex01">

**39.1** 分别平移 $E$、平移 $F$，或同时将 $E,F$ 换成 $E/\kappa,\kappa F$（$\kappa>0$）。说明对应集中算子如何通过酉变换保持同一组特征值。

</div>

<div data-mb-exercise="ch39-ex02">

**39.2** 某个区间集中算子的迹 $d=40$，并已证实 $D\le3/2$。用定理 39.2 求落在 $[1/4,3/4]$ 的特征值数目上界，并给 $\#\{\lambda_j\ge3/4\}$ 一个整数范围。

</div>

<div data-mb-exercise="ch39-ex03">

**39.3** 当 $0<d=LW\le1$ 时，用 $E$ 上的归一化常数向量证明
$$
 \lambda_1\ge d-\pi^2 d^3/36,\qquad \sum_{j\ge2}\lambda_j\le \pi^2 d^3/36.
$$
可利用 $|\sin v-v|\le |v|^3/6$。

</div>

<div data-mb-exercise="ch39-ex04">

**39.4** 若一个单位输入 $g\in L^2(E)$ 与前 $m$ 个集中算子特征向量正交，求它能在 $F$ 内保留的最大频率能量。说明为什么用前 $m$ 个高能方向做正交排除比随便排除 $m$ 个方向更有效。

</div>

<div data-mb-exercise="ch39-ex05">

**39.5** 对支撑在 $E$ 的输入 $g$，只保留带外观测 $R g=\mathbf1_{\mathbb R\setminus F}\widehat g$。证明这个线性映射在其值域内有有界的逆，并求其精确范数。为什么这次可以说界取到？

</div>

[本章习题解答](SOLUTIONS.md#第三十九章)
