# 第一百一十七章 多项式的熵：逆分支标签与全纯轨迹图面积

在 Green 平衡概率下，给定非临界目标点的每个逆分支具有相同权重。因此每次迭代的逆分支标签能产生恰为 $\log d$ 的新信息量。然而要证明这确实等于整个系统的熵，还需要排除更快速的信息增长。本章通过一个直接的复几何估计做到这一点：把长度为 $n$ 的轨迹映入 $\mathbb C^n$ 中的全纯曲线，利用曲线面积的局部下界与迭代多项式的次数上界，控制可区分轨迹的数目。这样就可同时证明平衡测度的测度熵和 Julia 集上的拓扑熵。

## 117.1 逆分支标签的独立性

设 $p$ 为次数 $d\ge2$ 的多项式，$J$ 为 Julia 集，$\mu$ 为 Green 平衡概率测度。临界值构成有限集 $E$，故其 $\mu$ 质量为零。对于任意 $w\notin E$，它有恰好 $d$ 个不同的有限原像。由于 Julia 集完全不变，$w\in J$ 时所有原像都在 $J$。

可以在 $J\setminus E$ 上 Borel 地标记这 $d$ 个原像：用不包含临界值的开圆盘可数覆盖 $\mathbb C\setminus E$；在每个圆盘上，多项式的 $d$ 个逆分支可以编号（无临界值的单连通圆盘上由有限覆盖的提升性质，所有分支全纯）。将每个点分配给覆盖中包含它的第一个圆盘，就得到 Borel 目标片，并在各片上采用该圆盘的编号。于是 $J$ 除去 $p^{-1}(E)$ 后可分成 Borel 集 $A_1,\ldots,A_d$，每个非临界目标恰有一个原像落于每个 $A_j$。剩余有限集记为 $A_0$，它为零测集。

第114章的计重转移算子和平衡性可用于任意有界 Borel 函数：对连续函数已有恒等式，有限覆盖上分支给出 Borel 平均，单调类定理将积分恒等式延伸至 Borel 指标及有界函数。于是对任意 Borel $B\subset J$，

$$
\mu(A_j\cap p^{-1}(B))=\frac1d\mu(B),\qquad 1\le j\le d.
$$

临界值集在右侧不贡献质量。反复应用该式，对任意 $i_0,\ldots,i_{n-1}\in\{1,\ldots,d\}$，

$$
\mu(A_{i_0}\cap p^{-1}(A_{i_1})\cap\cdots\cap p^{-(n-1)}(A_{i_{n-1}}))=d^{-n}.
$$

故由这些标签生成的长度 $n$ 轨迹词在 $d^n$ 种可能中均匀，标签信息熵正好为 $n\log d$。这并不声称这些标签完全决定几乎所有初始点；下界只需要一个能产生该信息量的有限可测分割。

## 117.2 全纯轨迹图的局部面积下界

在 $\mathbb C^n$ 中考虑轨迹图

$$
\Gamma_n=\{\Phi_n(z)=(z,p(z),\ldots,p^{\circ(n-1)}(z)):z\in\mathbb C\}.
$$

它是光滑全纯嵌入的复曲线，因为第一坐标是 $z$ 本身，并且嵌入是固有的（proper，紧集原像紧）。其诱导欧氏面积元为 $\sum_{j=0}^{n-1}|(p^{\circ j})'(z)|^2dA(z)$。确切地说全纯参数的两条实切向量正交且长度相同，平方长度为该和。

对任意中心 $Z_0\in\Gamma_n$ 和半径 $r>0$，记 $\mathcal A(r)$ 为 $\Gamma_n$ 在开欧氏球 $B(Z_0,r)$ 内的面积。我们证明

$$
\mathcal A(r)\ge\pi r^2.
$$

在全纯参数下诱导度量是共形的，且曲线上各欧氏坐标函数是调和的。因为是二维等距浸入，$\sum_\ell\|\nabla_{\Gamma_n}Z_\ell\|^2=2$（这里 $Z_\ell$ 为全部 $2n$ 个实坐标）。由乘积微分，

$$
\Delta_{\Gamma_n}|Z-Z_0|^2=4.
$$

对于距离函数 $\rho=|Z-Z_0|$ 的正则正半径 $r$，应用曲面散度定理，

$$
4\mathcal A(r)
=2r\int_{\{\rho=r\}}|\nabla_{\Gamma_n}\rho|\,ds
\le 2r\int_{\{\rho=r\}}\frac{1}{|\nabla_{\Gamma_n}\rho|}\,ds.
$$

因为表面距离梯度是环境单位径向向量的投影，其模不超过一。由余面积公式，最后的积分是 $\mathcal A'(r)$（几乎处处）。严格地，参数中的 $\rho^2$ 为非恒定实解析函数，梯度的同时零集具有二维面积零：至少有一个偏导数非恒为零，其零集面积零。故面积可完全由余面积积分表达，在任意远离零的有限半径区间上绝对连续。于是 $\mathcal A'(r)\ge2\mathcal A(r)/r$ 几乎处处，$\mathcal A(r)/r^2$ 非减。中心是光滑嵌入的点，局部小球面积比趋于 $\pi$（在切平面图坐标中缩放，导数趋于线性等距模型）。固有性避免有别的远参数分支聚到该点。取小半径极限即得结论。这个二维常数独立于环境复维数 $n$。

## 117.3 拓扑熵上界

设 $J\subset\{|z|\le R\}$，由完全不变性，对 $z\in J$ 有 $|p^{\circ j}(z)|\le R$。长度 $n$ 的 Bowen 距离为

$$
d_n(z,w)=\max_{0\le j<n}|p^{\circ j}(z)-p^{\circ j}(w)|.
$$

令 $s_n(\varepsilon)$ 为 $J$ 中两两 Bowen 距离至少 $\varepsilon>0$ 的点集的最大基数。紧性保证其有限。若有这样一个点集，则轨迹图中相应点的欧氏距离至少 $\varepsilon$，所以半径 $\varepsilon/3$ 的球两两不交。每球中的曲线面积至少 $\pi(\varepsilon/3)^2$。这些球中曲线上的每一个点都满足各复坐标模至多 $R+\varepsilon/3=:R'$。因而其总面积受参数原像区域

$$
D_n=\{z:|p^{\circ j}(z)|\le R'\ \text{对所有 }0\le j<n\}
$$

上的面积约束。由全纯映射面积换元式（计原像重数），

$$
\int_{D_n}\sum_{j=0}^{n-1}|(p^{\circ j})'(z)|^2dA(z)
\le\pi(R')^2\sum_{j=0}^{n-1}d^j
=\pi(R')^2\frac{d^n-1}{d-1}.
$$

对每个 $j$，面积换元使用 $p^{\circ j}$ 的次数至多 $d^j$（恒等映射对应 $j=0$）。临界值有限，不影响二维面积积分。综上

$$
s_n(\varepsilon)\le
\frac{9(R+\varepsilon/3)^2}{\varepsilon^2(d-1)}d^n.
$$

以分离集定义拓扑熵 $h_{\rm top}(p|_J)=\lim_{\varepsilon\downarrow0}\limsup_{n\to\infty}n^{-1}\log s_n(\varepsilon)$，得到 $h_{\rm top}(p|_J)\le\log d$。

## 117.4 测度熵与拓扑上界的衔接

对任意有限 Borel 分割 $\mathcal P=(P_1,\ldots,P_m)$，令 $H(\mathcal P)=-\sum_i\mu(P_i)\log\mu(P_i)$，约定 $0\log0=0$。分割熵率为

$$
h_\mu(p,\mathcal P)=\lim_{n\to\infty}\frac1n H\left(\bigvee_{j=0}^{n-1}p^{-j}\mathcal P\right).
$$

极限由不变性、熵的次可加性和 Fekete 引理存在。测度熵取所有有限分割的上确界。117.1 的标签分割直接给 $h_\mu(p)\ge\log d$。

为了完整给出上界，不必引用变分原理。任取分割 $\mathcal P$，选两两不交紧集 $K_i\subset P_i$，使剩余集 $K_0=J\setminus\bigcup_iK_i$ 的质量 $\delta$ 任意小。令 $\mathcal Q=(K_0,K_1,\ldots,K_m)$。因为在 $K_i$（$i\ge1$）上 $\mathcal P$ 标签已经确定，条件熵满足 $H(\mathcal P\mid\mathcal Q)\le\delta\log m$。由熵的链式法则及不变性，

$$
h_\mu(p,\mathcal P)\le h_\mu(p,\mathcal Q)+\delta\log m.
$$

选 $\varepsilon>0$ 小于不同非空 $K_i$ 之间距离的一半（若只有一个非空集，任取正值）。长度 $n$ 的最大 $\varepsilon$ 分离集同时提供开 Bowen 球覆盖：否则可加入未覆盖点。将每个点赋给第一个覆盖它的中心，以该中心编号和其 $\mathcal Q$ 轨迹的零标签位置掩码编码点的 $\mathcal Q$ 轨迹词。确切地说，两个点具有同一中心及同一零位置掩码，则任一非零位置的两点 Bowen 距离小于 $2\varepsilon$，不可能落于不同的非空 $K_i$。故它们的词相同。中心编号的熵至多 $\log s_n(\varepsilon)$；而每个零标签二元掩码位由不变性具有概率 $\delta$，其联合熵至多 $nH_2(\delta)$，其中 $H_2(\delta)=-\delta\log\delta-(1-\delta)\log(1-\delta)$。所以

$$
h_\mu(p,\mathcal Q)\le\log d+H_2(\delta).
$$

令 $\delta\downarrow0$，得到任意分割的熵率不超过 $\log d$，最终

$$
\boxed{h_\mu(p)=\log d=h_{\rm top}(p|_J).}
$$

最后一个等号除了已证上界，还需要拓扑熵至少为测度熵：上述中心-掩码编码证明也直接给 $h_\mu(p,\mathcal P)\le h_{\rm top}(p|_J)$，所以不依赖变分原理。我们没有在此证明最大熵概率测度的唯一性。

## 117.5 习题

<div data-mb-exercise="ch117-ex01">

利用逆分支标签的平衡性恒等式严格归纳长度 $n$ 的词概率为 $d^{-n}$，并计算其 Shannon 熵。

</div>

<div data-mb-exercise="ch117-ex02">

对全纯轨迹图 $\Phi_n$ 逐项计算诱导度量、面积元及 $\Delta_{\Gamma_n}|Z-Z_0|^2=4$。

</div>

<div data-mb-exercise="ch117-ex03">

当 $p(z)=z^d$ 时，直接计算轨迹图在参数圆盘 $|z|\le1$ 上的面积，核对面积上界的次数和。

</div>

<div data-mb-exercise="ch117-ex04">

证明最大 $\varepsilon$ 分离集给出半径 $\varepsilon$（开球）的覆盖，并证明中心编号和零掩码共同决定分割 $\mathcal Q$ 的轨迹词。

</div>

<div data-mb-exercise="ch117-ex05">

由有限分割的条件熵证明 $h_\mu(p,\mathcal P)\le h_\mu(p,\mathcal Q)+\delta\log m$。再用面积上界完成测度熵上界，解释为何不需要证明逆分支标签分割是生成分割。

</div>

[本章习题解答](SOLUTIONS.md#第一百一十七章)
