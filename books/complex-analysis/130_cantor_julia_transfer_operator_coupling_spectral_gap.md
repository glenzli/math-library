# 第一百三十章 Cantor Julia 系统的转移算子、正特征函数与谱隙

第126章由圆柱熵证明几何压力严格凸且连续可微，但未建立其解析性或相关函数衰减速率。本章在同一符号系统的 Lipschitz 函数空间中构造转移算子的正特征函数，再归一化为补入首符号的 Markov 算子。利用共同首符号导致的度量收缩以及匹配概率的 Lipschitz 估计，建立该算子的指数收敛、谱隙和相关衰减，为下一章的解析压力与方差公式奠定基础。

## 130.1 符号 Lipschitz 空间与转移算子

沿用 $p(z)=z^2-c$（$c\ge3$）、二元符号空间 $\Sigma$、编码 $\pi_{\rm cod}$ 及势函数 $\phi(\omega)=\log|p'(\pi_{\rm cod}\omega)|$。第122章给出逆分支统一收缩常数 $q<1$。取 $\theta=q$，定义符号度量

$$
d_\theta(\omega,\eta)=\theta^{N(\omega,\eta)}
$$

其中 $N(\omega,\eta)$ 为共同初始符号数，若两词相同则距离为零。该度量诱导紧的乘积拓扑，且对任一符号 $i$，补入相同首符号使距离恰乘 $\theta$。由共同前缀的圆柱长度收缩，编码点距离至多 $2\beta\theta^{N(\omega,\eta)}$。同时 $|p'(x)|=2|x|$ 在该 Cantor Julia 集上有严格正下界，具体地，令 $a_0=\sqrt{c-\beta}>0$，则任意两个编码点 $x,y\in J$ 满足 $|x|,|y|\ge a_0$，从而 $|\log(2|x|)-\log(2|y|)|\le a_0^{-1}||x|-|y||\le a_0^{-1}|x-y|$。由编码点的距离界可取 $\operatorname{Lip}_{d_\theta}(\phi)\le2\beta/a_0$。

在复 Banach 空间 $\mathcal B=\operatorname{Lip}(\Sigma,d_\theta)$ 中使用范数 $\|f\|_{\mathcal B}=\|f\|_\infty+\operatorname{Lip}(f)$，其完备性由一致极限及 Lipschitz 差分估计得到。对实参数 $s$，定义有界线性转移算子

$$
(\mathcal L_s f)(\omega)=\sum_{i\in\{-,+\}}e^{-s\phi(i\omega)}f(i\omega).
$$

算子的有界性由乘积 Lipschitz 不等式、权重函数有界且 Lipschitz，以及补入首符号的收缩性得到。记 $\phi_n(\omega)=\sum_{j=0}^{n-1}\phi(\sigma^j\omega)$，则迭代展开为

$$
\mathcal L_s^n f(\omega)=\sum_{|w|=n} e^{-s\phi_n(w\omega)}f(w\omega).
$$

对固定 $w$、任意后缀 $\omega,\eta$，

$$
|\phi_n(w\omega)-\phi_n(w\eta)|
\le\operatorname{Lip}(\phi)\sum_{j=0}^{n-1}\theta^{n-j}d_\theta(\omega,\eta)
\le C_0d_\theta(\omega,\eta).
$$

其中 $C_0=\operatorname{Lip}(\phi)\theta/(1-\theta)$ 与 $n,w$ 无关。上述关于后缀的统一变差界用于比较几何压力与转移算子的增长率。

## 130.2 首正特征函数的构造

记 $\lambda_s=e^{P(s)}>0$。由第126章圆柱长度与势和的统一差及配分函数估计，

$$
c_s\le h_n(\omega):=\lambda_s^{-n}\mathcal L_s^n1(\omega)\le C_s
$$

具体地，由 $|-\log l_w-\phi_n(w\omega)|\le\log C$，对任意实参数 $s$ 有 $C^{-|s|}l_w^s\le e^{-s\phi_n(w\omega)}\le C^{|s|}l_w^s$。按全部长度 $n$ 的词求和，再利用 126.1 中的 $C^{\pm|s|}e^{nP(s)}$ 配分函数界，故可取 $c_s=C^{-2|s|}$、$C_s=C^{2|s|}$。由上一节的一致变差界还可获得 $h_n$ 的统一 Lipschitz 常数：相同词对应的两个后缀权重之比位于 $e^{-|s|C_0d_\theta}$ 和 $e^{|s|C_0d_\theta}$ 之间，故两权重之差的绝对值至多为 $C'_s d_\theta$ 乘以其中一个权重。对全部词求和，并利用 $h_n$ 的上界，得到 $\operatorname{Lip}(h_n)\le C''_s$。

考虑 Cesàro 平均

$$
\bar h_N=\frac1N\sum_{n=0}^{N-1}h_n.
$$

这些平均函数仍具有统一的正下界、上界及 Lipschitz 界。由 Arzelà–Ascoli 定理，存在一致收敛子列，其极限为正 Lipschitz 函数 $h_s$。由于

$$
\lambda_s^{-1}\mathcal L_s\bar h_N-\bar h_N=(h_N-h_0)/N\to0
$$

于一致范数，而 $\mathcal L_s$ 在一致范数有界，取极限得

$$
\boxed{\mathcal L_s h_s=\lambda_s h_s.}
$$

上述正特征函数构造不依赖一般的转移算子正特征函数定理。由 $h_s$ 的严格正性和关于 $\omega$ 的统一正下界可知，乘以 $h_s$ 和乘以 $1/h_s$ 均在 $\mathcal B$ 上给出有界可逆乘法算子。

## 130.3 归一化 Markov 算子

定义

$$
(\mathcal P f)(\omega)=\frac{\mathcal L_s(h_sf)(\omega)}
{\lambda_s h_s(\omega)}
=\sum_{i\in\{-,+\}}p_i(\omega)f(i\omega),
\quad
p_i(\omega)=\frac{e^{-s\phi(i\omega)}h_s(i\omega)}
{\lambda_s h_s(\omega)}.
$$

由特征函数方程，$\sum_i p_i(\omega)=1$。两个概率都为正 Lipschitz 函数，紧性给 $p_i\ge b_s>0$（此处 $b_s\le1/2$）。因此 $\mathcal P1=1$ 且 $\mathcal P$ 是正 Feller Markov 算子。它可以解释为给定当前后缀 $\omega$，按概率 $p_i(\omega)$ 随机补入首符号，得到下一后缀 $i\omega$。

构造该 Markov 算子的不变概率：从任意点质量 $\delta_{\omega_0}$ 出发，取 $\frac1N\sum_{n=0}^{N-1}(\mathcal P^*)^n\delta_{\omega_0}$ 的弱收敛子列。因为空间紧且 $\mathcal P$ 保持连续函数，首尾相消说明任何极限 $\pi$ 满足 $\mathcal P^*\pi=\pi$。存在性并未要求提前证明路径收缩；唯一性和速率将在下面建立。有限分支的 Borel 权重公式也定义了 $\mathcal P$ 对所有有界 Borel 函数的作用。对不变概率 $\pi$，连续测试下的等式 $\int\mathcal P f\,d\pi=\int f\,d\pi$ 由有界函数的单调类定理延拓至有界 Borel 测试，因此后面的可测函数积分恒等式同样有效。

## 130.4 耦合收缩及谱隙

对两个后缀 $\omega,\eta$，采用二元概率的最大匹配耦合：以概率 $\min(p_i(\omega),p_i(\eta))$ 两边同时选符号 $i$，其余质量分配给不匹配的符号。总匹配概率至少 $2b_s$，不匹配概率等于 $|p_+(\omega)-p_+(\eta)|\le L_p d_\theta(\omega,\eta)$，其中 $L_p$ 是固定 Lipschitz 常数。

为了建立全距离范围上的收缩估计，取 $A\ge1$ 足够大，使 $\theta+L_p/A=:\kappa<1$，定义以下等价有界度量

$$
D(\omega,\eta)=\min(1,A d_\theta(\omega,\eta)).
$$

这是一个度量，因为 $t\mapsto\min(1,t)$ 非减且次可加，并有 $d_\theta\le D\le A d_\theta$。若 $D(\omega,\eta)<1$，匹配时距离乘以 $\theta$，不匹配时距离至多为1。因此在上述耦合下，

$$
\mathbb E[D(\omega_1,\eta_1)\mid\omega,\eta]
\le \theta A d_\theta(\omega,\eta)+L_p d_\theta(\omega,\eta)
\le\kappa D(\omega,\eta).
$$

若初距 $D=1$，下一步距离仍至多1，所以对所有初始对，一步条件期望不增。

选择整数 $K$ 使 $A\theta^K\le1/2$。当初始距 $D=1$，连续 $K$ 步都匹配的条件概率至少 $(2b_s)^K$（逐步条件概率乘积），在该事件上末距至多1/2，其他事件至多1，所以

$$
\mathbb E D(\omega_K,\eta_K)
\le1-\tfrac12(2b_s)^K.
$$

当初距 $D<1$，第一步已期望收缩至 $\kappa D$，随后对全距离的非增估计逐步应用，故末距期望仍不超过 $\kappa D$。令 $\kappa_0=\max(\kappa,1-(2b_s)^K/2)<1$，两情形统一得到 $K$ 步收缩

$$
\mathbb E D(\omega_K,\eta_K)\le\kappa_0D(\omega,\eta).
$$

上述耦合可逐层构造，因为每步的状态转移仅涉及有限个符号选择，且两个边际分别为原 Markov 转移。对任意复值 Lipschitz 函数，

$$
|\mathcal P^Kf(\omega)-\mathcal P^Kf(\eta)|
\le\operatorname{Lip}_D(f)\mathbb E D(\omega_K,\eta_K).
$$

重复使用 $K$ 步收缩及一步不增估计，得到

$$
\operatorname{Lip}_D(\mathcal P^n f)
\le\kappa_0^{\lfloor n/K\rfloor}\operatorname{Lip}_D(f).
$$

对前面构造的不变概率 $\pi$，积分差分得到同样速率的 $\|\mathcal P^n f-\pi(f)\|_\infty$ 界，因为 $D\le1$。又 $D$ 与 $d_\theta$ 等价，所以存在 $C>0,\gamma\in(0,1)$ 使

$$
\boxed{\|\mathcal P^nf-\pi(f)1\|_{\mathcal B}\le C\gamma^n\|f\|_{\mathcal B}.}
$$

例如可取 $\gamma=\kappa_0^{1/K}$，并将取整和等价度量产生的常数计入 $C$。由 Lipschitz 函数在连续函数空间中的一致稠密性（有限圆柱阶梯函数已构成一族稠密的 Lipschitz 函数），任一其他不变概率与 $\pi$ 对全部 Lipschitz 测试函数的积分相同，故不变概率唯一。

谱隙亦可精确定义：令 $\Pi f=\pi(f)1$，$\ker\pi$ 为其闭补空间，则 $\mathcal P=\Pi+N$，其中 $\Pi N=N\Pi=0$，$\|N^n\|\le C\gamma^n$。对 $|z|>\gamma$，Neumann 级数 $\sum_{n\ge0}z^{-n-1}N^n$ 在算子范数中收敛，并由有限部分和乘 $zI-N$ 的恒等式取极限知其为双侧逆。空间分解为常数函数子空间与 $\ker\pi$ 的拓扑直和；在前者上 $\mathcal P$ 为恒等，后者上 $\mathcal P=N$，谱均位于 $|z|\le\gamma$。因此特征值1孤立且代数重数为一，其余谱位于上述圆盘内。由乘法共轭，$\mathcal L_s$ 的首特征值 $\lambda_s$ 同样简单孤立，其他谱在半径 $\lambda_s\gamma$ 内。

## 130.5 归一化算子不变概率与 Gibbs 概率的一致性

由于 $\mathcal P(f\circ\sigma)=f$，对 $\pi$ 积分得 $\int f\circ\sigma\,d\pi=\int f\,d\pi$，故它也对左移不变。对词 $w$ 的指标函数（它在符号度量中为 Lipschitz），转移公式给

$$
\mathcal P^n\mathbf1_{[w]}(\omega)
=e^{-nP(s)} e^{-s\phi_n(w\omega)}\frac{h_s(w\omega)}{h_s(\omega)},
\qquad |w|=n.
$$

由 $h_s$ 的正下界与上界，以及势和与几何长度的统一比较，积分后得到 $\pi([w])\asymp e^{-nP(s)}l_w^s$，常数与词无关。因此 $\pi$ 满足几何 Gibbs 圆柱界，取对数积分并除以 $n$ 得 $h(\pi)=P(s)+s\chi_\pi$（过程与第126章的有限层熵论证一致），故其达到压力变分最大值。由该章唯一性，$\pi=\nu_s$。

对平衡概率识别中的熵率等式，可直接验证如下：$\pi$ 的 Gibbs 界给 $-\log\pi([w])=nP(s)-s\log l_w+O(1)$，该误差与 $w,n$ 无关。又由 125.1 的长度比较及 $\pi$ 的移位不变性，$-\sum_{|w|=n}\pi([w])\log l_w=n\chi_\pi+O(1)$。两式求和后除以 $n$，取极限即得 $h(\pi)=P(s)+s\chi_\pi$，完全满足第126章的变分等式。

由此知该概率在全部圆柱上具有正质量，且存在指数相关衰减。对于 Lipschitz 函数 $f$ 和有界可测函数 $g$，利用 $\mathcal P^n((g\circ\sigma^n)f)=g\mathcal P^nf$ 以及不变性，可得

$$
\left|\int (g\circ\sigma^n)f\,d\nu_s-\nu_s(g)\nu_s(f)\right|
\le C\gamma^n\|f\|_{\mathcal B}\|g\|_\infty.
$$

下一章将采用上述谱隙进行压力函数的解析扰动，并建立渐近方差公式。

## 习题

<div data-mb-exercise="ch130-ex01">

证明符号势函数 $\phi$ 的 Lipschitz 性及 $\phi_n(w\omega)$ 关于后缀的统一变差估计。

</div>
<div data-mb-exercise="ch130-ex02">

由配分函数界和 Arzelà–Ascoli 构造 $\mathcal L_s$ 的严格正 Lipschitz 特征函数，核对 Cesàro 平均的残余公式。

</div>
<div data-mb-exercise="ch130-ex03">

构造二元概率的最大匹配耦合，证明采用截断度量 $D$ 时近距离与远距离两种情况下的 $K$ 步收缩。

</div>
<div data-mb-exercise="ch130-ex04">

从耦合 Lipschitz 收缩推导唯一不变概率、指数范数收敛与简单孤立谱的结论。

</div>
<div data-mb-exercise="ch130-ex05">

证明归一化不变概率就是 $\nu_s$，并导出相关衰减估计与全部圆柱正质量。

</div>

[本章习题解答](SOLUTIONS.md#第一百三十章)
