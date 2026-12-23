# 第十六章　核在对角线上发散，积分方程为什么仍然好用

[第十四章](14_finite_rank_fredholm_approximation_and_residual_certificates.md)直接用核的一致连续性来逼近积分算子。但若核形似 $|x-y|^{-1/2}$，每个输出点都正好碰到一个发散点。按采样值逼近核会失败，连“一致误差”都没有有限值。是不是因此连原积分都不稳定？

关键在于一条很窄的对角邻域虽然高，积分质量却小。本章先量掉这条窄带以后损失了多少，再量输出点挪动时整条核的积分变化。这样既能证明算子紧性和 Fredholm 可解性，又能找到在一般条件下不能再提高的输出平滑度。

## 16.1 对角线上不取值也能积分

取 $0<\alpha<1$，记 $\beta=1-\alpha$。在 $[0,1]^2$ 上设 $a$ 连续，可为复值，$A=\|a\|_\infty$。令
$$
(Kf)(x)=\int_0^1 a(x,y)|x-y|^{-\alpha}f(y)\,dy .
$$
在 $x=y$ 处并不规定发散值参与点态乘法，积分只取几乎处处的核。输入可先取任意 $L^\infty([0,1])$ 元素（按几乎处处相等识别）；积分对每个 $x$ 都绝对收敛，且
$$
\sup_{0\le x\le1}\int_0^1 |x-y|^{-\alpha}dy
=\sup_x\frac{x^\beta+(1-x)^\beta}{\beta}
=\frac{2^\alpha}{\beta}.
$$
中间公式按 $y<x$ 和 $y>x$ 分开积分；最大点为 $1/2$，由 $r^\beta$ 凹性或直接求导得到。因此 $\|Kf\|_\infty\le A\,2^\alpha\|f\|_\infty/\beta$。

**命题 16.1（截掉峰顶的算子误差）。** 对 $0<\varepsilon\le1$，令
$$
(K_\varepsilon f)(x)=\int_0^1 a(x,y)\max(|x-y|,\varepsilon)^{-\alpha}f(y)\,dy .
$$
则
$$
\|K-K_\varepsilon\|_{L^\infty\to C}\le
\frac{2A\alpha}{\beta}\varepsilon^\beta.
$$
当 $a\equiv1$ 且 $\varepsilon\le1/2$ 时取等。

**证明。** $K_\varepsilon$ 有连续核，对有界输入给连续函数。在 $|x-y|>\varepsilon$ 处两个核相同；其余每侧误差的积分不超过
$\int_0^\varepsilon(r^{-\alpha}-\varepsilon^{-\alpha})dr=(\alpha/\beta)\varepsilon^\beta$。
两侧加起来，再乘 $A\|f\|_\infty$ 即得对输出一致范数的界。所以 $K_\varepsilon f$ 一致趋于 $Kf$，后者确属 $C([0,1])$。当 $a=1$ 取 $f=1$、$x=1/2$，两侧积分都可做满，故界精确。

## 16.2 平移后的两个奇点如何比较

**引理 16.2（奇异核的积分平移界）。** 对任意实数 $x,x'$，设 $d=|x-x'|$，则
$$
\int_{\mathbb R}\bigl||x-y|^{-\alpha}-|x'-y|^{-\alpha}\bigr|\,dy
=\frac{2^{1+\alpha}}{\beta}\,d^\beta .
$$

**证明。** $d=0$ 直接成立，以下平移到 $x=0,x'=d>0$。左边对中点 $d/2$ 反射不变；在 $y<d/2$ 第一项较大，可去掉绝对值。将这一半拆为 $y<0$ 与 $0<y<d/2$。第一段换 $r=-y$ 后，在 $[0,R]$ 上积分为
$$
\frac{R^\beta-(R+d)^\beta+d^\beta}{\beta}\longrightarrow d^\beta/\beta,
$$
因为 $0<\beta<1$。第二段积分为 $(2(d/2)^\beta-d^\beta)/\beta$。两段之和乘 $2$ 即得公式。这里比较的是核之差；单个核在无界实线上并不可积，不能各自积分再相减。

**定理 16.3（输出的 Hölder 指数）。** 若 $a$ 在首变量上一致 Lipschitz，常数为 $L_x$，即 $|a(x,y)-a(x',y)|\le L_x|x-x'|$，则每个 $f\in L^\infty$ 都满足
$$
|Kf(x)-Kf(x')|
\le\|f\|_\infty\left(\frac{A\,2^{1+\alpha}}{\beta}|x-x'|^\beta
+\frac{L_x\,2^\alpha}{\beta}|x-x'|\right).
$$
因此 $K$ 把有界输入送入一族一致有界且一致 $\beta$-Hölder 的函数。若只知道 $a$ 在首变量为指数 $\gamma\in(0,1]$ 的一致 Hölder，第二项中距离换成 $\gamma$ 次方，得到输出指数 $\min(\beta,\gamma)$。

**证明。** 在核之差中先固定系数 $a(x,y)$ 比较两个奇异因子，积分界用引理 16.2；剩下系数之差乘 $|x'-y|^{-\alpha}$，积分至多第一节的质量上界乘 $L_xd$。两项再乘 $\|f\|_\infty$。若有 Hölder 系数，唯一区别是这一步用 $L_xd^\gamma$。在单位区间上 $0\le d\le1$，较大幂次的项可由较小幂次控制，故得到所称统一指数。

**例 16.4（边界处的斜率真的会变尖）。** 取 $a=1,f=1$。则 $Kf(x)-Kf(0)=x^\beta/\beta+((1-x)^\beta-1)/\beta$，第二项为 $O(x)$。因此
$$
\lim_{x\downarrow0}\frac{Kf(x)-Kf(0)}{x^\beta}=\frac1\beta .
$$
这表明不能为所有这样的输入保证比 $\beta$ 更大的全区间 Hölder 指数。边界的这个例子不意味着每个光滑输入的所有内点都有同样的尖头。

## 16.3 紧性和 Fredholm 可解性并不要求核有界

**定理 16.5（弱奇异 Fredholm 二择）。** 仅假设本章开头的连续系数 $a$ 与 $0<\alpha<1$。在空间 $C([0,1])$ 上，$K$ 是紧算子。给定 $\lambda\in\mathbb C$，若 $(I-\lambda K)u=0$ 只有零解，则对每个 $g\in C([0,1])$，$(I-\lambda K)u=g$ 有唯一解，且逆是有界算子。若齐次方程有非零解，就不能对所有 $g$ 都说有唯一解。

**证明。** 每个 $K_\varepsilon$ 有连续核：一致有界的输入产生一致有界、等度连续的输出，所以由 Arzelà–Ascoli 它是紧算子。命题 16.1 说明 $K$ 是这些算子的范数极限，故也紧。也可以直接把 $K_\varepsilon$ 的输出在有限网格上线性插值，得到[第十四章](14_finite_rank_fredholm_approximation_and_residual_certificates.md)的有限秩范数近似；先令 $\varepsilon$ 小，再选足够细的输出网格，就能写 $K=F+E$，其中 $F$ 有限秩，且 $|\lambda|\|E\|<1$。

令 $R=(I-\lambda E)^{-1}$，由 Neumann 级数有界。分解
$$
I-\lambda K=(I-\lambda E)(I-\lambda RF).
$$
第二因子是恒等减有限秩算子。把 $RF$ 写成有限维分解 $UV$，第十四章的矩阵公式表明第二因子可逆当且仅当其核为零；零核时该有界逆由有限矩阵逆生成。所以齐次方程的核为零便推出整个可解和稳定性。若核非零，则 $g=0$ 已经不唯一。$\lambda=0$ 时算子恒等，结论也成立。

知道“核有发散点”并不能推断有共振，知道“它积分小”也不能推断在所有 $\lambda$ 都有逆。精确可解性由齐次空间决定；实际算近似解时还要核查逆对扰动能放大多少。

## 习题

[查看本章题解](SOLUTIONS.md#第十六章)

<div data-mb-exercise="ch16-ex01">

**练习 16.1（算子最大质量）。** 若 $a\equiv1$，求 $K$ 在 $C([0,1])$ 一致范数上的精确范数。以此给出一个对所有 $g\in C([0,1])$ 都保证唯一解的 Neumann 条件，并给逆范数界。

</div>

<div data-mb-exercise="ch16-ex02">

**练习 16.2（端点只有半边截断带）。** 取 $a=f=1$，$0<\varepsilon\le1/2$。分别求 $(K-K_\varepsilon)f(0)$ 和 $(K-K_\varepsilon)f(1/2)$，说明差异来自哪里。

</div>

<div data-mb-exercise="ch16-ex03">

**练习 16.3（线性输入的对称性）。** 取 $a=1$、$f(y)=y$，计算 $Kf(x)$，并核对 $Kf(x)+Kf(1-x)=K1(x)$。

</div>

<div data-mb-exercise="ch16-ex04">

**练习 16.4（系数比奇点本身更不平滑）。** 固定 $0<\gamma<\beta$，取 $a(x,y)=x^\gamma$ 和 $f=1$。证明输出在 $x=0$ 不满足任何指数超过 $\gamma$ 的 Hölder 界，指出仅靠奇异幂次推断 $\beta$ 的哪一项漏掉了。

</div>

<div data-mb-exercise="ch16-ex05">

**练习 16.5（可解时解的平滑上限）。** 在定理 16.3 的 Lipschitz 系数假设下，设 $g\in C^\theta([0,1])$，$0<\theta\le1$，且方程有连续解 $u$。证明 $u\in C^{\min(\beta,\theta)}$。若 $|\lambda|A\,2^\alpha/\beta<1$，给出显式的 $[u]_{C^{\min(\beta,\theta)}}$ 上界。

</div>
