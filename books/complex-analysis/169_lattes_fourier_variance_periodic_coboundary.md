# 第一百六十九章 Lattès 渐近方差的 Fourier 公式与周期余边界判据

上一章给出的中心极限定理允许零方差，但零方差究竟何时发生，尚需判别。本章利用复环面的整数频率结构，将方差拆成每条频率链上系数之和的模平方。再用扩张环面非常显式的周期点闭合构造证明：零方差与所有周期轨道的中心化总和为零完全等价。这让统计退化、可观测的抵消和动力系统的余边界统一在一个可验证的结论中。

## 169.1 方差为零的点态余边界

保持第168章记号，$f$ 是实 Lipschitz 函数且 $\mu(f)=0$，$h=\sum_{k\ge1}P^kf$，$m=f+h-Uh$。概率 $\mu$ 具有满支撑（任意非空球面开集的环面原像非空且开，有正 Haar 测度）。所以 $m$ 连续和 $\sigma^2=\int m^2d\mu=0$ 蕴含 $m$ 在所有点为零。由定义，

$$
\sigma^2=0\quad\Longrightarrow\quad
f=Uh-h .
$$

反过来，若某有界函数 $g$ 在 $\mu$ 几乎处处满足 $f=Ug-g$，则 $S_nf=U^ng-g$ 几乎处处成立（不变性保证有限多个零测异常的原像仍是零测），故 $\|S_nf\|_2\le2\|g\|_\infty$，结合方差极限得 $\sigma^2=0$。若 $g$ 连续且关系点态成立，则对任一周期点 $T^n x=x$ 有

$$
\sum_{j=0}^{n-1}f(T^jx)=g(T^nx)-g(x)=0 .
$$

因此零方差必然导致每一条闭周期轨道的观测总和为零。这里的函数 $f$ 已减去共同的 $\mu$ 均值；不能对未中心化观测直接要求周期总和为零。

## 169.2 频率分链与方差的精确计算

记 $E=\mathbb R^2/\Lambda$ 为复环面，$A$ 为复乘 $c$ 对应的实相似线性映射，$A\Lambda\subset\Lambda$ 且 $\|Az\|=|c|\|z\|$。设 $B=A^T$，对偶格为

$$
\Gamma=\{\xi\in\mathbb R^2:\langle \xi,\lambda\rangle\in\mathbb Z
\text{ 对所有 }\lambda\in\Lambda\}.
$$

则 $B\Gamma\subset\Gamma$。记环面符号商映射为 $\pi:E\to X$，平方可积观测 $\widetilde f=f\circ\pi$ 关于归一化 Haar 测度的 Fourier 系数为 $\widehat f(\xi)$（简化记号），相应字符 $e_\xi(z)=e^{2\pi i\langle \xi,z\rangle}$。由第165章的环面逆像平均，对于任意字符，

$$
P_E e_\eta=\begin{cases}e_{B^{-1}\eta},&\eta\in B\Gamma,\\0,&\eta\notin B\Gamma,\end{cases}
\qquad U_E e_\eta=e_{B\eta}.
$$

理由是逆像格商核上的非平凡字符平均为零，若 $\eta=B\xi$，字符在每一逆像都等于目标的 $e_\xi$。转移与复合算子都保持符号对称函数，因此这些环面公式对球面观测的提升适用。由对偶关系或 Parseval，$\widehat{P^kf}(\xi)=\widehat f(B^k\xi)$，也有 $\widehat{Uh}(\xi)=\widehat h(B^{-1}\xi)$ 若 $\xi\in B\Gamma$，否则为零。

定义原始频率集合 $\mathcal R=\Gamma\setminus B\Gamma$，其中自动不含零。每个非零频率 $\eta\in\Gamma$ 唯一写成

$$
\eta=B^\ell \xi,\qquad \ell\ge0,\quad \xi\in\mathcal R.
$$

事实上若 $\eta$ 在像格中就唯一向回除以 $B$，每步长度缩小 $1/|c|$，若永不停止将产生任意小的非零格点，与格的离散性矛盾。唯一性则来自 $B$ 单射及停止条件。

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

外层平方和必有限，因为等于 $\|m\|_{L^2(\mu)}^2$。这里没有交换一个未经证明绝对收敛的双重和；先求每条链上的一致级数系数，再对 $m$ 用 Parseval。

零方差当且仅当每条频率链的系数和均为零。若 $\widetilde f$ 本来为有限 Fourier 多项式，这变成有限精确线性约束。对一般 Lipschitz 函数仍可用逐链截断，尾部单条链误差至多 $D_QL\rho^{K+1}/(1-\rho)$，其中 $K$ 是最后保留的下标。这一个逐链尾界不自动意味着任意无穷多链同时截断后的总平方误差也具有相同常数。

## 169.3 偶对称观测的显式例子

取 $\Lambda=\mathbb Z+i\mathbb Z$、$c=b$ 为整数 $b\ge2$，于是 $B=bI$，原始频率是两个整数坐标并非都被 $b$ 整除的向量。选一条原始频率 $\xi$，考虑有限实余弦组合

$$
\widetilde f(z)=\sum_{j=0}^J a_j\cos(2\pi\langle b^j\xi,z\rangle),
\qquad a_j\in\mathbb R .
$$

其为偶函数，可以落到符号商 $X$；均值零且在商距离下 Lipschitz。它只占 $\xi$ 和 $-\xi$ 两条链，每条链上的系数分别为 $a_j/2$，从而

$$
\sigma^2=\tfrac12\left(\sum_{j=0}^Ja_j\right)^2 .
$$

例如当 $\widetilde f=\cos(2\pi\langle \xi,z\rangle)+\cos(2\pi\langle b\xi,z\rangle)$，单次方差为 $1$，渐近方差却为 $2$；同频链上的相邻观测相关导致加强。若第二项改为减号，单次方差仍为 $1$，但渐近方差为零，因为它恰是一个望远镜差 $g(Az)-g(z)$，其中 $g(z)=-\cos(2\pi\langle\xi,z\rangle)$。

还可验证正负抵消的一般有限结构：当 $\sum a_j=0$，置 $c_j=-\sum_{i=0}^j a_i$ 对 $0\le j<J$，取 $g=\sum_{j=0}^{J-1}c_j\cos(2\pi\langle b^j\xi,z\rangle)$。那么 $Ug-g$ 的首项系数为 $-c_0=a_0$，中间项为 $c_{j-1}-c_j=a_j$，最后为 $c_{J-1}=a_J$，故余边界显式得到。这也展示了零方差并不意味着观测函数处处为零。

## 169.4 环面近返回点的周期闭合估计

现在证明周期总和条件反过来也足以推出余边界。设 $F:E\to\mathbb R$ 是 Lipschitz 函数，常数为 $L_E$；假设对每个 $n\ge1$ 和每个 $A^n p=p$ 的环面点 $p$，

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

因此整段轨道和式与周期轨道和式的差受 Lipschitz 界控制，得到

$$
\boxed{\left|\sum_{j=0}^{n-1}F(A^jx)\right|
\le \frac{L_E\rho}{(1-\rho)^2}d_E(A^nx,x).}
$$

这个闭合估计不仅说明近返回段的和式小，还给了与段长无关的 Lipschitz 常数。这里利用环面的线性扩张结构直接构造周期点，不调用一般双曲动力系统的闭合引理。

## 169.5 从稠密轨道延拓余边界

先说明扩张环面存在稠密正向轨道。任意非空开集 $O\subset E$ 包含投影的一小复平面圆盘；经过 $A^n$ 后对应圆盘半径乘 $|c|^n$。半径超过格的有限覆盖半径时，其投影覆盖全部环面。所以 $A^nO=E$ 对充分大的 $n$ 成立。环面可数基记为 $(O_j)_{j\ge1}$，则每个 $\bigcup_{n\ge0}A^{-n}O_j$ 都开且稠密（任意开集的一次充分大迭代覆盖 $O_j$）。由 Baire 类别定理（紧度量空间为 Baire 空间），它们的交非空，选 $x_0$ 于交中，就有稠密正向轨道 $x_k=A^k x_0$。这些点互异，否则轨道最终周期，不能稠密于非有限环面。

定义轨道上的函数 $g(x_k)=\sum_{j=0}^{k-1}F(x_j)$，空和为零。若 $m>k$，第4节对 $x=x_k,n=m-k$ 给

$$
|g(x_m)-g(x_k)|
\le\frac{L_E\rho}{(1-\rho)^2}d_E(x_m,x_k).
$$

所以 $g$ 在稠密轨道上 Lipschitz，唯一连续延拓到整环面且仍有此 Lipschitz 常数。轨道上的 $F(x_k)=g(x_{k+1})-g(x_k)$ 因连续性延拓至所有点，故 $F=g\circ A-g$。

对球面观测取 $F=f\circ\pi$。它为偶函数且环面 Lipschitz 常数至多 $\operatorname{Lip}_{d_Q}(f)$。如果球面所有周期点的 $f$ 和式为零，则每个 $A$ 周期点的像也是相应 $T$ 周期点，故第4节假设成立。上述 $g$ 未必为偶函数，但用 $\overline g(z)=(g(z)+g(-z))/2$ 代替它，因为 $A$ 与取负号交换，仍有 $F=\overline g\circ A-\overline g$。$\overline g$ 为偶 Lipschitz 函数，因而下降到 $X$ 的函数 $g_Q$；其商 Lipschitz 常数不变（选取两种符号中的最短环面距离比较）。于是 $f=g_Q\circ T-g_Q$ 点态成立。

综合各节，对中心化实 Lipschitz 球面观测，以下条件等价：

- 中心极限定理的渐近方差为零；
- 每条原始频率链的 Fourier 系数和均为零；
- 存在 Lipschitz 函数 $g_Q$ 使 $f=g_Q\circ T-g_Q$；
- 对每个 $T^nx=x$，长度 $n$ 的轨道和式均为零。

这里从最后一项到余边界使用的是特定 Lattès 模型的环面结构，而不是未经证明将对应关系推广到任意有理动力系统。

## 习题

<div data-mb-exercise="ch169-ex01">

证明零方差与有界余边界的关系，并解释怎样从满支撑及连续性得到点态而非只有几乎处处的余边界。

</div>

<div data-mb-exercise="ch169-ex02">

证明对偶格原始频率分链的存在唯一性，推导 Fourier 方差公式，说明内层级数为什么绝对收敛。

</div>

<div data-mb-exercise="ch169-ex03">

计算有限同链余弦组合的单次方差、渐近方差以及有限余边界的系数；再给出两条不同原始频率链时方差如何相加。

</div>

<div data-mb-exercise="ch169-ex04">

验证近返回点的周期闭合构造，推导与轨道段长无关的观测和式界。

</div>

<div data-mb-exercise="ch169-ex05">

用开集扩张及 Baire 定理建立稠密轨道，从周期轨道条件构造 Lipschitz 余边界并完成符号商下降。

</div>

[本章习题解答](SOLUTIONS.md#第一百六十九章)
