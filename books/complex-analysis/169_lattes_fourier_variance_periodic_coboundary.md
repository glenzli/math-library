# 第一百六十九章 Lattès 渐近方差的 Fourier 表达与周期判据

本章研究 Lattès 轨道中心极限定理中渐近方差为零的判别条件。利用复环面的对偶格与 Fourier 展开，将渐近方差表示为各频率链上系数和的模平方之和。再由扩张环面的周期闭合估计，建立零方差、余边界及中心化观测的周期轨道和为零之间的等价关系。

## 169.1 零方差与点态余边界

保持第168章记号，$f$ 是实 Lipschitz 函数且 $\mu(f)=0$，$h=\sum_{k\ge1}P^kf$，$m=f+h-Uh$。概率 $\mu$ 具有满支撑（任意非空球面开集的环面原像非空且开，有正 Haar 测度）。所以 $m$ 连续和 $\sigma^2=\int m^2d\mu=0$ 蕴含 $m$ 在所有点为零。由定义，

$$
\sigma^2=0\quad\Longrightarrow\quad
f=Uh-h .
$$

反过来，若某有界实值 Borel 函数 $g$ 在 $\mu$ 几乎处处满足 $f=Ug-g$，则 $S_nf=U^ng-g$ 几乎处处成立（不变性保证有限多个零测异常的原像仍是零测），故 $\|S_nf\|_2\le2\|g\|_\infty$，结合方差极限得 $\sigma^2=0$。若 $g$ 连续且关系点态成立，则对任一周期点 $T^n x=x$ 有

$$
\sum_{j=0}^{n-1}f(T^jx)=g(T^nx)-g(x)=0 .
$$

因此，零方差蕴含每条周期轨道的观测和为零。此处 $f$ 已减去共同的 $\mu$ 均值；未经中心化的观测一般不满足该条件。

## 169.2 原始频率链与渐近方差

记 $E=\mathbb R^2/\Lambda$ 为复环面，$A$ 为复乘 $c$ 对应的实相似线性映射，$A\Lambda\subset\Lambda$ 且 $\|Az\|=|c|\|z\|$。设 $B=A^T$，对偶格为

$$
\Gamma=\{\xi\in\mathbb R^2:\langle \xi,\lambda\rangle\in\mathbb Z
\text{ 对所有 }\lambda\in\Lambda\}.
$$

由 $B\Gamma\subset\Gamma$，对偶格在频率映射下封闭。记环面符号商映射为 $\pi:E\to X$，平方可积观测 $\widetilde f=f\circ\pi$ 关于归一化 Haar 测度的 Fourier 系数简记为 $\widehat f(\xi)$，相应字符为 $e_\xi(z)=e^{2\pi i\langle \xi,z\rangle}$。第165章的环面逆像平均公式给出：

$$
P_E e_\eta=\begin{cases}e_{B^{-1}\eta},&\eta\in B\Gamma,\\0,&\eta\notin B\Gamma,\end{cases}
\qquad U_E e_\eta=e_{B\eta}.
$$

理由是逆像格商核上的非平凡字符平均为零，若 $\eta=B\xi$，字符在每一逆像都等于目标的 $e_\xi$。转移与复合算子都保持符号对称函数，因此这些环面公式对球面观测的提升适用。由对偶关系或 Parseval，$\widehat{P^kf}(\xi)=\widehat f(B^k\xi)$，也有 $\widehat{Uh}(\xi)=\widehat h(B^{-1}\xi)$ 若 $\xi\in B\Gamma$，否则为零。

定义原始频率集合 $\mathcal R=\Gamma\setminus B\Gamma$，其中自动不含零。每个非零频率 $\eta\in\Gamma$ 唯一写成

$$
\eta=B^\ell \xi,\qquad \ell\ge0,\quad \xi\in\mathcal R.
$$

事实上，若 $\eta$ 属于像格，则可唯一向回除以 $B$；每步长度缩小因子为 $1/|c|$。若此过程不终止，则产生模长任意小的非零格点，与格的离散性矛盾。表示的唯一性由 $B$ 的单射性及终止条件推出。

对 $\xi\in\mathcal R$，$Uh$ 的该频率系数为零，而 $h$ 的一致收敛定义给 $\widehat h(\xi)=\sum_{k\ge1}\widehat f(B^k\xi)$。故

$$
\widehat m(\xi)=\sum_{k=0}^\infty\widehat f(B^k\xi),
\qquad\xi\in\mathcal R .
$$

这个级数绝对收敛，因为第168章 $\|P^kf\|_\infty=O(\rho^k)$，单个 Fourier 系数的模不超过此界。另一方面 $Pm=0$ 意味着 $\widehat m(B\eta)=0$ 对所有 $\eta\in\Gamma$ 成立，包括零频率。由 Parseval 恒等式（环面 Fourier 理论），且 $\pi$ 推前 Haar 为 $\mu$，

$$
\boxed{\sigma^2=\sum_{\xi\in\mathcal R}
\left|\sum_{k\ge0}\widehat f(B^k\xi)\right|^2 .}
$$

外层平方和有限，因为它等于 $\|m\|_{L^2(\mu)}^2$。证明先确定各链的 Fourier 系数，再对 $m$ 应用 Parseval 恒等式，因此不涉及未经论证的无穷双重求和换序。

零方差等价于每条频率链的系数和均为零。若 $\widetilde f$ 为有限 Fourier 多项式，该条件化为有限组精确线性约束。一般 Lipschitz 函数也可作逐链截断；单条链的尾项误差不超过 $D_QL\rho^{K+1}/(1-\rho)$，其中 $K$ 为最后保留的下标。这一逐链上界并不直接给出所有无穷链同时截断时的平方误差总界。

对于 Fourier 级数论证，需要的是逐频率的系数连续性，而非 Fourier 级数逐点收敛：取第168章一致收敛的部分和 $h_M=\sum_{k=1}^M P^k f$，由 Haar 概率积分有 $|\widehat h_M(\xi)-\widehat h(\xi)|\le\|h_M-h\|_\infty$。同时原始频率集合不含零，且对 $B$ 的非零向量长度扩大因子为 $|c|$；故每一频率链恰有一个原始点，正反号分别属于不同的链。

## 169.3 有限余弦组合的渐近方差

取 $\Lambda=\mathbb Z+i\mathbb Z$、$c=b$ 为整数 $b\ge2$，于是 $B=bI$，原始频率是两个整数坐标并非都被 $b$ 整除的向量。选一条原始频率 $\xi$，考虑有限实余弦组合

$$
\widetilde f(z)=\sum_{j=0}^J a_j\cos(2\pi\langle b^j\xi,z\rangle),
\qquad a_j\in\mathbb R .
$$

该函数为偶函数，因而可下降到符号商 $X$；其均值为零，且关于商距离为 Lipschitz 函数。其频率支撑仅涉及 $\xi$ 和 $-\xi$ 两条链，每条链上的系数为 $a_j/2$，故

$$
\sigma^2=\tfrac12\left(\sum_{j=0}^Ja_j\right)^2 .
$$

例如当 $\widetilde f=\cos(2\pi\langle \xi,z\rangle)+\cos(2\pi\langle b\xi,z\rangle)$，单次方差为 $1$，渐近方差却为 $2$；同频链上的相邻观测相关导致加强。若第二项改为减号，单次方差仍为 $1$，但渐近方差为零，因为它恰是一个望远镜差 $g(Az)-g(z)$，其中 $g(z)=-\cos(2\pi\langle\xi,z\rangle)$。

还可验证正负抵消的一般有限结构：当 $\sum a_j=0$，若 $J=0$ 则观测为零，取 $g=0$；若 $J\ge1$，置 $c_j=-\sum_{i=0}^j a_i$ 对 $0\le j<J$，取 $g=\sum_{j=0}^{J-1}c_j\cos(2\pi\langle b^j\xi,z\rangle)$。在 $J\ge1$ 的情形，$Ug-g$ 的首项系数为 $-c_0=a_0$，中间项为 $c_{j-1}-c_j=a_j$，最后为 $c_{J-1}=a_J$，故余边界显式得到。这也展示了零方差并不意味着观测函数处处为零。

在有限余弦组合中，频率 $b^j\xi$ 非零，其 Haar 均值为零；各频率既不相等也不互为相反数，故这些余弦项正交，每一项的平方积分为 $1/2$。因此单次方差为 $\frac12\sum_{j=0}^J a_j^2$。若加入另一原始频率 $\eta\ne\pm\xi$ 所对应的余弦链，则涉及四条互异原始频率链，渐近方差等于两组各自渐近方差之和。

![图169-1](figures/169_fourier_frequency_chains.svg)

图169-1　方格上 $B=2I$ 的两个原始余弦频率链，分别沿 $(1,0)$ 和 $(3,0)$ 的倍数展开。节点标记正频率的横坐标；真实余弦项对应正负两条互异 Fourier 链。复合算子 $U$ 将频率加倍，转移算子 $P$ 将可被2整除的频率减半，并把原始频率处的模式映为零。若第一组余弦系数为 $(1,-2,1)$，则单次方差为3，但链上系数和为零，渐近方差为零。第二组仅含 $2\cos(2\pi\langle(3,0),z\rangle)$，其渐近方差为2。其余各项系数均为零。两组不同原始链的渐近方差相加；图示说明上述精确公式的既有数学内容，不表示对任意无穷 Fourier 级数作统一截断。

## 169.4 周期闭合估计

下面由周期轨道和条件推出余边界。设 $F:E\to\mathbb R$ 为 Lipschitz 函数，常数为 $L_E$。假设对任意 $n\ge1$ 及任意满足 $A^n p=p$ 的环面点 $p$，均有

$$
\sum_{j=0}^{n-1}F(A^jp)=0.
$$

不要求 $n$ 是最小周期。给任意 $x=[\zeta]_\Lambda$ 及 $n\ge1$，选择 $\lambda\in\Lambda$ 使

$$
\epsilon=\|A^n\zeta-\zeta-\lambda\|=d_E(A^n x,x).
$$

令 $\delta=A^n\zeta-\zeta-\lambda$ 及 $\zeta_p=\zeta-(A^n-I)^{-1}\delta$。因为 $A$ 为扩张相似映射，$A^n-I$ 可逆且逆范数不超过 $(|c|^n-1)^{-1}$（由逆三角不等式）。于是 $(A^n-I)\zeta_p=\lambda$，故 $p=[\zeta_p]$ 满足 $A^np=p$。并对 $0\le j<n$，

$$
d_E(A^jx,A^jp)
\le\frac{|c|^j\epsilon}{|c|^n-1}
\le \frac{\rho^{n-j}}{1-\rho}\epsilon .
$$

由 Lipschitz 条件估计轨道和与对应周期轨道和之差，得

$$
\boxed{\left|\sum_{j=0}^{n-1}F(A^jx)\right|
\le \frac{L_E\rho}{(1-\rho)^2}d_E(A^nx,x).}
$$

闭合估计将近返回轨道的观测和控制在返回距离的固定倍数之内，且常数与轨道段长无关。证明利用扩张相似映射的线性结构。

实际上，保留尚未放宽的估计可得更小的常数。令 $s=|c|>1$，则

$$
\sum_{j=0}^{n-1}\frac{s^j}{s^n-1}=\frac1{s-1}=\frac{\rho}{1-\rho}.
$$

因此上述闭合界甚至以 $L_E\rho/(1-\rho)$ 为统一常数；原方框的较宽上界当然仍成立。相应地，下一节构造的余边界的 Lipschitz 常数也可用这个较小常数控制。

## 169.5 稠密轨道上的余边界构造

先说明扩张环面存在稠密正向轨道。任意非空开集 $O\subset E$ 包含投影的一小复平面圆盘；经过 $A^n$ 后对应圆盘半径乘 $|c|^n$。半径超过格的有限覆盖半径时，其投影覆盖全部环面。所以 $A^nO=E$ 对充分大的 $n$ 成立。环面可数基记为 $(O_j)_{j\ge1}$，则每个 $\bigcup_{n\ge0}A^{-n}O_j$ 都开且稠密（任意开集的一次充分大迭代覆盖 $O_j$）。由 Baire 类别定理（紧度量空间为 Baire 空间），它们的交非空，选 $x_0$ 于交中，就有稠密正向轨道 $x_k=A^k x_0$。这些点互异，否则轨道最终周期，不能稠密于非有限环面。

定义轨道上的函数 $g(x_k)=\sum_{j=0}^{k-1}F(x_j)$，空和为零。若 $m>k$，第4节对 $x=x_k,n=m-k$ 给

$$
|g(x_m)-g(x_k)|
\le\frac{L_E\rho}{(1-\rho)^2}d_E(x_m,x_k).
$$

因此 $g$ 在稠密轨道上为 Lipschitz 函数，唯一延拓为整环面上具有相同 Lipschitz 常数的连续函数。关系 $F(x_k)=g(x_{k+1})-g(x_k)$ 在稠密轨道上成立，故由连续性导出全环面上的余边界恒等式 $F=g\circ A-g$。

对球面观测取 $F=f\circ\pi$。它为偶函数且环面 Lipschitz 常数至多 $\operatorname{Lip}_{d_Q}(f)$。如果球面所有周期点的 $f$ 和式为零，则每个 $A$ 周期点的像也是相应 $T$ 周期点，故第4节假设成立。上述 $g$ 未必为偶函数，但用 $\overline g(z)=(g(z)+g(-z))/2$ 代替它，因为 $A$ 与取负号交换，仍有 $F=\overline g\circ A-\overline g$。$\overline g$ 为偶 Lipschitz 函数，因而下降到 $X$ 的函数 $g_Q$；其商 Lipschitz 常数不变（选取两种符号中的最短环面距离比较）。于是 $f=g_Q\circ T-g_Q$ 点态成立。

综合各节，对中心化实 Lipschitz 球面观测，以下条件等价：

- 中心极限定理的渐近方差为零；
- 每条原始频率链的 Fourier 系数和均为零；
- 存在 Lipschitz 函数 $g_Q$ 使 $f=g_Q\circ T-g_Q$；
- 对每个 $T^nx=x$，长度 $n$ 的轨道和式均为零。

最后一项推出余边界的证明依赖于 Lattès 映射的扩张环面结构；上述等价关系不直接推广到任意有理动力系统。

## 习题

<div data-mb-exercise="ch169-ex01">

证明零方差与有界余边界的关系，并解释怎样从满支撑及连续性得到点态而非只有几乎处处的余边界。

</div>

<div data-mb-exercise="ch169-ex02">

证明对偶格原始频率分链的存在唯一性，推导 Fourier 方差公式，说明内层级数为什么绝对收敛。

</div>

<div data-mb-exercise="ch169-ex03">

计算有限同链余弦组合的单次方差、渐近方差以及有限余边界的系数；再给出两个不同且不互为相反数的原始频率所对应的余弦链时方差如何相加。

</div>

<div data-mb-exercise="ch169-ex04">

验证近返回点的周期闭合构造，推导与轨道段长无关的观测和式界。

</div>

<div data-mb-exercise="ch169-ex05">

用开集扩张及 Baire 定理建立稠密轨道，从周期轨道条件构造 Lipschitz 余边界并完成符号商下降。

</div>

[本章习题解答](SOLUTIONS.md#第一百六十九章)
