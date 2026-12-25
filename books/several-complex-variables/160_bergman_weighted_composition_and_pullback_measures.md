# 第一百六十章　Bergman 加权复合算子与像测度

给定球内全纯映射 $\varphi$，把函数 $f$ 换成 $f\circ\varphi$，表面上只是很自然的坐标代换。但是 Bergman 范数还取决于积分体积；当映射压缩某些复方向而使像集中在靠近边界的区域时，范数比可能变得很大。本章把这一问题化为前面已经解决过的正测度嵌入问题。除了给出一般判据，还通过球上的具体全纯多项式映射，说明一元复分析中的某些良好性质不能直接搬到高维空间中。

## 160.1　算子与像测度

取单位球 $\mathbb B^n$，两个权重 $\alpha,\beta>-1$，采用第 154 章的未归一化体积 $dV_\alpha(z)=(1-|z|^2)^\alpha dV(z)$，记 $\delta(z)=1-|z|^2$ 和 $p=n+1+\alpha$。令 $\varphi:\mathbb B^n\to\mathbb B^n$ 及 $h:\mathbb B^n\to\mathbb C$ 均全纯。加权复合规则定义为

$$
 W_{h,\varphi}f(z)=h(z)f(\varphi(z)).
\tag{160.1}
$$

一般先把右侧当作全纯函数，而不先假定它属于目标空间 $A^2_\beta$。若要使 $W_{h,\varphi}:A^2_\alpha\to A^2_\beta$ 成为有界算子，代入常数 $1$ 就知必须有 $h\in A^2_\beta$。以下先假设这一条件成立。定义有限正 Borel 测度

$$
 \mu(E)=\int_{\varphi^{-1}(E)}|h(z)|^2\,dV_\beta(z)
           \qquad(E\subseteq\mathbb B^n\text{ 为 Borel 集}).
\tag{160.2}
$$

它是对原测度 $|h|^2dV_\beta$ 沿 $\varphi$ 所取的像测度，不要求 $\varphi$ 单射、满秩，甚至不要求有复逆映射。由非负可测函数的积分变换，逐点定义的全纯函数满足

$$
 \|W_{h,\varphi}f\|_\beta^2=\int |f(w)|^2\,d\mu(w),
\tag{160.3}
$$

等式允许两端都是无穷大。先没有有界性假设就证明这条恒等式，才能用它来判定输出函数何时确实平方可积。

**定理 160.1。** 对固定 $0<r<1$，映射 (160.1) 定义一个有界算子的充要条件是 $h\in A^2_\beta$ 及

$$
 \sup_{a\in\mathbb B^n}
 \frac{\int_{\varphi^{-1}(D(a,r))}|h(z)|^2\,dV_\beta(z)}{\delta(a)^p}<\infty .
\tag{160.4}
$$

紧性的充要条件是 $h\in A^2_\beta$ 及上述比例在 $|a|\to1$ 时趋于零。若算子有界，其范数等于 $J_\mu:A^2_\alpha\to L^2(\mu)$ 的范数。

**证明。** 常数测试给必要的 $h$ 条件，在此条件下 (160.2) 为有限测度。由 (160.3)，目标范数恰等于第 155 章嵌入 $J_\mu$ 的范数，有界判据和范数等式直接来自定理 155.1。两个算子的紧性也等价：对任意原空间有界序列 $(f_j)$，任意两项像的范数距离在两个目标空间中相同（把 (160.3) 用于 $f_j-f_k$）。两个目标空间均完备，因而像序列的范数收敛子列存在性等价。现在应用定理 155.2 得所述极限判据。证毕。

## 160.2　值域内缩与常值映射

若 $\sup_{z\in\mathbb B^n}|\varphi(z)|\le R<1$，且 $h\in A^2_\beta$，(160.2) 的像测度集中在紧内部球上，所以由定理 160.1，$W_{h,\varphi}$ 紧。也可以不用测度判据直接看出：对于有界弱零序列 $f_j$，第 155.2 节知 $f_j$ 在该紧球上一致趋零，于是

$$
 \|W_{h,\varphi}f_j\|_\beta
 \le \|h\|_\beta\sup_{|w|\le R}|f_j(w)|\longrightarrow0 .
$$

这说明像与边界保持距离有很强的紧性后果。特别地，$\varphi\equiv a$ 时 $Wf=f(a)h$；若 $h\ne0$，它秩为一，精确范数为

$$
 \|W\|=\|h\|_\beta\sqrt{K_\alpha(a,a)}.
\tag{160.5}
$$

上界来自再生核的 Cauchy–Schwarz 不等式，等号由归一化核 $k_a$ 达到。

逆命题并不只由映射的几何值域判断。比如令 $\varphi(z)=z$、$\beta>\alpha$、$h=1$。值域是整个球，却由第 155.4 节得到从 $A^2_\alpha$ 向 $A^2_\beta$ 的紧嵌入。这是因为目标权重抑制了边界质量，并非映射内缩导致。

## 160.3　同权重自同构与酉加权复合

回到 $\beta=\alpha$。对 $a\in\mathbb B^n$，令 $\phi_a$ 为第 154 章的球自同构，满足 $\phi_a(a)=0$、$\phi_a(0)=a$ 和 $\phi_a^2=\operatorname{id}$。球自同构的边界距离和实 Jacobian 公式给出

$$
 \begin{aligned}
 \delta(\phi_a(z))&=\frac{\delta(a)\delta(z)}
                              {|1-\langle z,a\rangle|^2},\\
 dV_\alpha(\phi_a(z))&=\frac{\delta(a)^p}
                              {|1-\langle z,a\rangle|^{2p}}\,dV_\alpha(z).
 \end{aligned}
\tag{160.6}
$$

这里的第二式表示在代换 $w=\phi_a(z)$ 下的带权体积关系。由于 $|\langle z,a\rangle|\le |a|<1$，体积因子在球上有一致正下界和有限上界。普通复合 $C_{\phi_a}f=f\circ\phi_a$ 因而有界且可逆（再次复合为恒等）。它不紧，否则其与有界逆的乘积会使无限维空间上的恒等算子紧。

进一步令

$$
 h_a(z)=\frac{\delta(a)^{p/2}}{(1-\langle z,a\rangle)^p},
\tag{160.7}
$$

非整数次幂由右半平面上的全纯对数确定，在 $z=0$ 处分母为 $1$。此时 $|h_a|^2$ 恰好等于 (160.6) 的体积因子。

**定理 160.2。** $U_af=h_a(f\circ\phi_a)$ 是 $A^2_\alpha$ 上的酉算子。

**证明。** 由 (160.6)，变换积分给 $\|U_af\|_\alpha^2=\|f\|_\alpha^2$，所以它是等距映射。要证明满射，对任意 $g\in A^2_\alpha$ 定义全纯函数 $f(w)=g(\phi_a(w))/h_a(\phi_a(w))$；分母无零。即使暂不知 $f$ 范数有限，非负积分的代换仍给 $\|f\|_\alpha^2=\|U_af\|_\alpha^2=\|g\|_\alpha^2<\infty$。而 $U_af=g$，故满射。一个复线性满射等距算子由极化恒等式保持内积，因而为酉算子。证毕。这个证明也适用于先后复合酉线性变换的其他球自同构。

## 160.4　高维球上的无界复合例子

在维数 $n\ge2$ 时，即使 $h=1$ 且 $\beta=\alpha$，球的全纯自映射也不自动给有界 Bergman 复合算子。考虑

$$
 \varphi(z)=(2z_1z_2,0,\ldots,0).
$$

由 $2|z_1z_2|\le |z_1|^2+|z_2|^2<1$，它确实把球内点映入球内。对测试单项式 $f_k(w)=w_1^k$，像函数为 $(2z_1z_2)^k$。沿用第 154 章的单项式范数公式

$$
 \|z^\nu\|_\alpha^2
 =\frac{\pi^n\Gamma(\alpha+1)\nu!}{\Gamma(p+|\nu|)},
 \qquad \nu!=\prod_{j=1}^n\nu_j!,
$$

得到精确比值

$$
 \frac{\|C_\varphi f_k\|_\alpha^2}{\|f_k\|_\alpha^2}
 =4^k\frac{k!\,\Gamma(p+k)}{\Gamma(p+2k)}.
\tag{160.8}
$$

利用 Gamma 比值渐近 $\Gamma(x+b)/\Gamma(x+c)\sim x^{b-c}$（固定实数 $b,c$，$x\to\infty$）及中央二项式系数 $\binom{2k}{k}\sim 4^k/\sqrt{\pi k}$，把 (160.8) 写成

$$
 \frac{4^k}{\binom{2k}{k}}
 \frac{\Gamma(p+k)}{\Gamma(k+1)}
 \frac{\Gamma(2k+1)}{\Gamma(p+2k)}
 \sim 2^{1-p}\sqrt{\pi k}\longrightarrow\infty .
$$

因此这些多项式的范数比没有统一上界，不能存在有界复合算子。这里并没有宣称对每个 $f$ 复合后都不再平方可积：仅一族多项式就足以否定有界性的普遍结论。这个薄像映射的边界集中作用，正是不能以一元结论替代多元 Carleson 质量判据的具体理由。

## 习题

<div data-mb-exercise="ch160-ex01">

**练习 160.1。** 对 $\varphi\equiv a$、非零 $h\in A^2_\beta$，求像测度、复合算子的秩与精确范数。

</div>

<div data-mb-exercise="ch160-ex02">

**练习 160.2。** 设 $\varphi$ 的值域包含在 $|w|\le R<1$，且 $h$ 全纯。证明 $W_{h,\varphi}:A^2_\alpha\to A^2_\beta$ 有界与紧的条件都恰为 $h\in A^2_\beta$。

</div>

<div data-mb-exercise="ch160-ex03">

**练习 160.3。** 令 $\varphi$ 为恒等映射、$h=1$，分别在 $\beta=\alpha$、$\beta>\alpha$、$\beta<\alpha$ 时判断 $W_{1,\varphi}:A^2_\alpha\to A^2_\beta$ 的有界性与紧性。

</div>

<div data-mb-exercise="ch160-ex04">

**练习 160.4。** 设 $\beta=\alpha$，用 (160.6) 推出普通复合 $C_{\phi_a}$ 的范数上界 $((1+|a|)/(1-|a|))^{p/2}$，并说明它与 $U_a$ 的紧性。

</div>

<div data-mb-exercise="ch160-ex05">

**练习 160.5。** 在 $\mathbb B^2$ 上取 $\alpha=0$ 和第 160.4 节映射。化简 (160.8) 为普通二项式系数与有理因子的乘积，并给出其增长阶。

</div>

[本章习题解答](SOLUTIONS.md#第一百六十章)
