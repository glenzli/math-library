# 第十一章　随机材料层很多时，均值与残余波动要分别算

把小块材料一层层随机叠在一起，即使每一层的导热率变化很大，整块材料的等效导热率也可能趋向一个固定值。关键是串联的层先累计热阻，不是先累计导热率。知道这一点可以用大数定律计算极限，但实验里永远只有有限层：换一叠材料，测到的等效导热率还会变。这两件事需要不同的估计，尤其平均导热率与热阻均值的倒数也不能在有限层时直接互换。

## 11.1 从样本的大数定律到确定的通量极限

取同一概率空间上的独立同分布系数 $A_0,A_1,\ldots$，满足 $0<\alpha\le A_j\le\beta$ 几乎处处。记 $B_j=1/A_j$、$\mu=\mathbb EB_0>0$、$\sigma^2=\operatorname{Var}(B_0)$。每层宽度为 $\varepsilon>0$，定义 $b_\varepsilon(x)=B_{\lfloor x/\varepsilon\rfloor}$ 对 $x\in[0,L]$；不同 $\varepsilon$ 读的是同一份无限样本的前若干层。

**定理 11.1（几乎处处的确定性极限）。** 对几乎每份样本，
$$
\sup_{0\le x\le L}\left|\int_0^x b_\varepsilon(s)\,ds-\mu x\right|\longrightarrow0.
\tag{11.1}
$$
因此 $b_\varepsilon\rightharpoonup^*\mu$ 于 $L^\infty(0,L)$，上一章的温度、通量和梯度正确子结论逐样本适用，极限导热率是 $a_{\rm eff}=1/\mu=1/\mathbb E(1/A_0)$。

**证明。** 写 $S_n=\sum_{j=0}^{n-1}(B_j-\mu)$ 且 $S_0=0$。由强大数定律，在一个概率一的事件上 $S_n/n\to0$。固定这样的样本，对任意 $\eta>0$，存在 $n_0$ 使 $n\ge n_0$ 时 $|S_n|\le\eta n$。若 $x=n\varepsilon+r$，$0\le r<\varepsilon$，（11.1）内偏差恰为 $\varepsilon S_n+r(B_n-\mu)$。对早期层用有限个 $|S_n|$ 的最大值乘 $\varepsilon$；其余层用 $\varepsilon|S_n|\le\eta L$，而末段余项由一致上界给 $O(\varepsilon)$。先令 $\varepsilon\to0$ 再令 $\eta\downarrow0$，得（11.1）。由原函数差值知在任意区间指标下的积分收敛；有限阶梯函数在 $L^1$ 中稠密，且 $b_\varepsilon$ 一致有界，故测试可扩展到全 $L^1$，得到弱星收敛。现在应用定理 10.2，不需要周期单胞。

## 11.2 有限层的表观导热率怎样波动

模型长度为 $L$，取 $n$ 个完整等宽层，设无体源且端温差不为零。若定义表观导热率 $a_n^{\rm app}$ 使导热关系与一个均匀介质的关系相同，由（10.1）得到
$$
a_n^{\rm app}=\frac1{\overline B_n},\qquad
\overline B_n=\frac1n\sum_{j=0}^{n-1}B_j. \tag{11.2}
$$

**定理 11.2（有限层的中心极限和平均偏差）。** 若 $\sigma^2>0$，则
$$
\sqrt n\left(a_n^{\rm app}-\frac1\mu\right)
\ \Longrightarrow\ \mathcal N\!\left(0,\frac{\sigma^2}{\mu^4}\right).
\tag{11.3}
$$
无论方差是否为零，
$$
\mathbb E a_n^{\rm app}
 =\frac1\mu+\frac{\sigma^2}{n\mu^3}+O(n^{-3/2}). \tag{11.4}
$$
同时有 $\mathbb E a_n^{\rm app}\ge1/\mu$，若 $\sigma^2>0$ 且 $n<\infty$，则严格大于。

**证明。** $B_j$ 有界，经典独立同分布中心极限定理给 $\sqrt n(\overline B_n-\mu)\Rightarrow \mathcal N(0,\sigma^2)$。用精确差式
$\sqrt n(a_n^{\rm app}-1/\mu)=-\sqrt n(\overline B_n-\mu)/(\mu\overline B_n)$，结合大数定律和 Slutsky 定理，得到（11.3）。看平均值须控制余项：令 $d=\overline B_n-\mu$，有代数恒等式
$$
\frac1{\mu+d}=\frac1\mu-\frac d{\mu^2}+\frac{d^2}{\mu^3}-\frac{d^3}{\mu^3(\mu+d)}.
$$
前三项的期望分别为 $1/\mu,0,\sigma^2/(n\mu^3)$。设 $Z_j=B_j-\mu$，则独立及零均值使四次展开仅保留四次同指标和两对指标，故 $\mathbb E d^4=n^{-4}(n\mathbb E Z_0^4+3n(n-1)\sigma^4)=O(n^{-2})$，于是 $\mathbb E|d|^3\le(\mathbb E|d|^4)^{3/4}=O(n^{-3/2})$。分母 $\mu+d=\overline B_n$ 统一正下界，得到（11.4）。Jensen 对 $x\mapsto1/x$ 给有限 $n$ 的期望不等式，因 $\overline B_n$ 方差非零时该函数严格凸，故是严格的。若 $\sigma^2=0$，所有层同一系数，无有限层波动。

### 延伸阅读

[Bal，Central Limits and Homogenization in Random Media](https://arxiv.org/abs/0710.0363) 研究比这里更一般的随机均匀化与高斯正确子。本章的（11.3）只针对无体源时的一个表观系数，不等于整个温度曲线的函数型中心极限定理。

## 习题

<div data-mb-exercise="ch11-ex01">

**11.1** 若各层 $A_j$ 等概率取 $1$ 与 $4$，求 $a_{\rm eff}$、（11.3）的渐近方差和（11.4）中 $1/n$ 的系数。

</div>

<div data-mb-exercise="ch11-ex02">

**11.2** 用 11.1 的两点材料取恰好 $n=2$ 层。枚举并精确求 $\mathbb E a_2^{\rm app}$。比较它与 $a_{\rm eff}$，不要把渐近偏差展开当作精确式。

</div>

<div data-mb-exercise="ch11-ex03">

**11.3** 改为先掷一次公平硬币选整体材料 $A=1$ 或 $A=4$，随后每层共用同一个 $A$。这时每层的边缘分布与 11.1 相同；它的表观导热率或温度通量是否有同样的确定极限？指出强大数论证中哪一步不再适用。

</div>

<div data-mb-exercise="ch11-ex04">

**11.4** 令 $L=1,\ \varepsilon=1/n$，写 $U_n=\sup_{0\le x\le1}|\int_0^x b_{1/n}(s)\,ds-\mu x|$。利用独立零均值增量的 Kolmogorov 最大不等式，给出 $\mathbb P(U_n\ge\delta)$ 的上界。说明为何只需在层端点检查这条原函数。

</div>

<div data-mb-exercise="ch11-ex05">

**11.5** 让每层的长度和导热率为独立同分布的成对随机变量 $(L_j,A_j)$，一对内部可相关，$L_j>0,\ \mathbb EL_j<\infty$，且导热率仍一致有界且正。在无体源情况下，对前 $n$ 个完整层写出表观系数的极限。若等概率出现 $(1,1)$ 和 $(3,3)$，求极限并与不计层宽时的调和平均比较。

</div>
