# 第一百三十章 Cantor Julia 转移算子的正特征函数与耦合谱隙

第126章以圆柱熵方法证明几何压力严格凸且连续可微，但没有证明更强的解析性或相关衰减率。本章转向同一符号系统的转移算子，在 Lipschitz 函数空间中构造正特征函数，再把算子归一化为从后缀随机补入一个符号的 Markov 算子。利用两个后缀同步选择符号时的几何靠近，以及匹配失败概率随距离减小的性质，我们将严格证明指数混合与谱隙，为下一章解析压力和方差公式建立所需的算子基础。

## 130.1 符号 Lipschitz 空间与转移算子

沿用 $p(z)=z^2-c$（$c\ge3$）、二元符号空间 $\Sigma$、编码 $\pi_{\rm cod}$ 及势函数 $\phi(\omega)=\log|p'(\pi_{\rm cod}\omega)|$。第122章给出逆分支统一收缩常数 $q<1$。取 $\theta=q$，定义符号度量

$$
d_\theta(\omega,\eta)=\theta^{N(\omega,\eta)}
$$

其中 $N(\omega,\eta)$ 为共同初始符号数，若两词相同则距离为零。该度量诱导紧的乘积拓扑，且对任一符号 $i$，补入相同首符号使距离恰乘 $\theta$。由共同前缀的圆柱长度收缩，编码点距离至多 $2\beta\theta^{N(\omega,\eta)}$。同时 $|p'(x)|=2|x|$ 在该 Cantor Julia 集上有严格正下界，因而 $\phi$ 关于 $d_\theta$ 是 Lipschitz 函数。

在复 Banach 空间 $\mathcal B=\operatorname{Lip}(\Sigma,d_\theta)$ 中使用范数 $\|f\|_{\mathcal B}=\|f\|_\infty+\operatorname{Lip}(f)$，其完备性由一致极限及 Lipschitz 差分估计得到。对实参数 $s$，定义有界线性转移算子

$$
(\mathcal L_s f)(\omega)=\sum_{i\in\{-,+\}}e^{-s\phi(i\omega)}f(i\omega).
$$

有界性来自乘积 Lipschitz 不等式、权重函数有界 Lipschitz 及补入首符号的收缩性。记 $\phi_n(\omega)=\sum_{j=0}^{n-1}\phi(\sigma^j\omega)$。展开迭代，有

$$
\mathcal L_s^n f(\omega)=\sum_{|w|=n} e^{-s\phi_n(w\omega)}f(w\omega).
$$

对固定 $w$、任意后缀 $\omega,\eta$，

$$
|\phi_n(w\omega)-\phi_n(w\eta)|
\le\operatorname{Lip}(\phi)\sum_{j=0}^{n-1}\theta^{n-j}d_\theta(\omega,\eta)
\le C_0d_\theta(\omega,\eta).
$$

其中 $C_0=\operatorname{Lip}(\phi)\theta/(1-\theta)$ 与 $n,w$ 无关。这一有界变差估计允许将配分函数的几何压力转成算子增长率。

## 130.2 正特征函数的构造

记 $\lambda_s=e^{P(s)}>0$。由第126章圆柱长度与势和的统一差及配分函数估计，

$$
c_s\le h_n(\omega):=\lambda_s^{-n}\mathcal L_s^n1(\omega)\le C_s
$$

对所有 $n,\omega$ 成立，正常数可依赖 $s$，与 $n,\omega$ 无关。上节的有界变差又保证 $h_n$ 有统一 Lipschitz 常数：同一词的权重在两个后缀中相比，其比值在 $e^{-|s|C_0d_\theta}$ 和 $e^{|s|C_0d_\theta}$ 之间，故权重差的绝对值至多 $C'_s d_\theta$ 乘其中一个权重。对词求和并使用 $h_n$ 的上界，就得 $\operatorname{Lip}(h_n)\le C''_s$。

考虑 Cesàro 平均

$$
\bar h_N=\frac1N\sum_{n=0}^{N-1}h_n.
$$

它们仍有统一正下界、上界及 Lipschitz 界。由 Arzelà–Ascoli，存在子列在一致范数中收敛到正 Lipschitz 函数 $h_s$。因为

$$
\lambda_s^{-1}\mathcal L_s\bar h_N-\bar h_N=(h_N-h_0)/N\to0
$$

于一致范数，而 $\mathcal L_s$ 在一致范数有界，取极限得

$$
\boxed{\mathcal L_s h_s=\lambda_s h_s.}
$$

这构造不需要现成的转移算子正特征函数定理。函数 $h_s$ 既正且有统一于 $\omega$ 的正下界，因此乘 $h_s$ 及乘 $1/h_s$ 都是 $\mathcal B$ 上的有界可逆乘法算子。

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

由特征函数方程，$\sum_i p_i(\omega)=1$。两个概率都为正 Lipschitz 函数，紧性给 $p_i\ge c>0$。因此 $\mathcal P1=1$ 且 $\mathcal P$ 是正 Feller Markov 算子。它可以解释为给定当前后缀 $\omega$，按概率 $p_i(\omega)$ 随机补入首符号，得到下一后缀 $i\omega$。

构造该 Markov 算子的不变概率：从任意点质量 $\delta_{\omega_0}$ 出发，取 $\frac1N\sum_{n=0}^{N-1}(\mathcal P^*)^n\delta_{\omega_0}$ 的弱收敛子列。因为空间紧且 $\mathcal P$ 保持连续函数，首尾相消说明任何极限 $\pi$ 满足 $\mathcal P^*\pi=\pi$。存在性并未要求提前证明路径收缩；唯一性和速率将在下面建立。

## 130.4 耦合收缩及谱隙

对两个后缀 $\omega,\eta$，采用二元概率的最大匹配耦合：以概率 $\min(p_i(\omega),p_i(\eta))$ 两边同时选符号 $i$，其余质量分配给不匹配的符号。总匹配概率至少 $2c$，不匹配概率等于 $|p_+(\omega)-p_+(\eta)|\le L_p d_\theta(\omega,\eta)$，其中 $L_p$ 是固定 Lipschitz 常数。

为在所有距离上得到统一收缩，取 $A\ge1$ 足够大使 $\theta+L_p/A=:\kappa<1$，定义有界等价度量

$$
D(\omega,\eta)=\min(1,A d_\theta(\omega,\eta)).
$$

它是度量，因为 $t\mapsto\min(1,t)$ 非减且次可加，且 $d_\theta\le D\le A d_\theta$。若 $D(\omega,\eta)<1$，两边匹配时距离恰乘 $\theta$，不匹配时距离至多1。因此在上述耦合下，

$$
\mathbb E[D(\omega_1,\eta_1)\mid\omega,\eta]
\le \theta A d_\theta(\omega,\eta)+L_p d_\theta(\omega,\eta)
\le\kappa D(\omega,\eta).
$$

若初距 $D=1$，下一步距离仍至多1，所以对所有初始对，一步条件期望不增。

选择整数 $K$ 使 $A\theta^K\le1/2$。当初始距 $D=1$，连续 $K$ 步都匹配的条件概率至少 $(2c)^K$（逐步条件概率乘积），在该事件上末距至多1/2，其他事件至多1，所以

$$
\mathbb E D(\omega_K,\eta_K)
\le1-\tfrac12(2c)^K.
$$

当初距 $D<1$，第一步已期望收缩至 $\kappa D$，随后对全距离的非增估计逐步应用，故末距期望仍不超过 $\kappa D$。令 $\kappa_0=\max(\kappa,1-(2c)^K/2)<1$，两情形统一得到 $K$ 步收缩

$$
\mathbb E D(\omega_K,\eta_K)\le\kappa_0D(\omega,\eta).
$$

这些耦合可以直接逐层构造，因为每步只有有限个符号选择，且每个边际恰是各自 Markov 转移。对任意复 Lipschitz 函数，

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

例如可取 $\gamma=\kappa_0^{1/K}$ 并将取整及度量常数并入 $C$。由 Lipschitz 函数在连续函数中的稠密性（有限圆柱阶梯函数即是一族稠密 Lipschitz 函数），任何另一不变概率与 $\pi$ 在所有 Lipschitz 测试上的积分相同，因此不变概率唯一。

谱隙亦可精确定义：令 $\Pi f=\pi(f)1$，$\ker\pi$ 为其闭补空间，则 $\mathcal P=\Pi+N$，其中 $\Pi N=N\Pi=0$，$\|N^n\|\le C\gamma^n$。Neumann 级数说明 $zI-N$ 在 $|z|>\gamma$ 时可逆；因而 $\mathcal P$ 的特征值1为简单孤立特征值，其他谱位于半径 $\gamma$ 的盘内。由乘法共轭，$\mathcal L_s$ 的首特征值 $\lambda_s$ 同样简单孤立，其他谱在半径 $\lambda_s\gamma$ 内。

## 130.5 归一化不变概率就是 Gibbs 概率

由于 $\mathcal P(f\circ\sigma)=f$，对 $\pi$ 积分得 $\int f\circ\sigma\,d\pi=\int f\,d\pi$，故它也对左移不变。对词 $w$ 的指标函数（它在符号度量中为 Lipschitz），转移公式给

$$
\mathcal P^n\mathbf1_{[w]}(\omega)
=e^{-nP(s)} e^{-s\phi_n(w\omega)}\frac{h_s(w\omega)}{h_s(\omega)},
\qquad |w|=n.
$$

由 $h_s$ 的正下界与上界，以及势和与几何长度的统一比较，积分后得到 $\pi([w])\asymp e^{-nP(s)}l_w^s$，常数与词无关。因此 $\pi$ 满足几何 Gibbs 球柱界，取对数积分并除以 $n$ 得 $h(\pi)=P(s)+s\chi_\pi$（过程与第126章的有限层熵论证一致），故其达到压力变分最大值。由该章唯一性，$\pi=\nu_s$。

特别它具有全部圆柱上的正质量及指数相关衰减。对于 Lipschitz 函数 $f$、有界可测 $g$，利用 $\mathcal P^n((g\circ\sigma^n)f)=g\mathcal P^nf$ 以及不变性，有

$$
\left|\int (g\circ\sigma^n)f\,d\nu_s-\nu_s(g)\nu_s(f)\right|
\le C\gamma^n\|f\|_{\mathcal B}\|g\|_\infty.
$$

这一谱隙会在下一章成为对压力求任意阶导数和研究方差的关键。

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
