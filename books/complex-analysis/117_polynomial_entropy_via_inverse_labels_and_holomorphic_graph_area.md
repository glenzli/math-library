# 第一百一十七章 多项式的测度熵与拓扑熵：逆分支分割与全纯轨迹图

在 Green 平衡概率下，给定非临界值，任一逆分支的条件权重相同。因此逆分支标签每步产生的熵为 $\log d$。为确定系统的熵，还需建立相应上界。本章将长度为 $n$ 的轨迹嵌入 $\mathbb C^n$ 中的全纯曲线，利用曲线面积的局部下界和迭代多项式次数给出的整体面积上界，估计分离轨迹的基数，从而同时确定 Green 平衡测度的测度熵及 Julia 集上的拓扑熵。

## 117.1 逆分支分割及标签的独立同分布

设 $p$ 为次数 $d\ge2$ 的多项式，$J$ 为 Julia 集，$\mu$ 为 Green 平衡概率测度。临界值构成有限集 $E$，故其 $\mu$ 质量为零。对于任意 $w\notin E$，它有恰好 $d$ 个不同的有限原像。由于 Julia 集完全不变，$w\in J$ 时所有原像都在 $J$。

在 $J\setminus E$ 上可对这 $d$ 个原像作 Borel 可测编号。取覆盖 $\mathbb C\setminus E$ 的可数开圆盘族，每个圆盘均不含临界值。由于多项式为固有映射，且在临界值以外无分歧，它在每个单连通圆盘上的原像由 $d$ 个单叶全纯逆分支给出。将目标点分配至包含它的第一个圆盘，所得 Borel 目标片两两不交；各片在每一逆分支下的像为 Borel 集（该分支是到其开像的同胚）。对相同编号的像取可数并，得到 $J\setminus p^{-1}(E)$ 的 Borel 分割 $A_1,\ldots,A_d$。对任一非临界值 $w\in J\setminus E$，每个 $A_j$ 中恰有一个 $w$ 的原像。剩余有限集记为 $A_0$，其测度为零。

第114章的计重转移算子及平衡关系可推广至任意有界 Borel 函数。在临界值以外，各逆分支的可数 Borel 分片给出 Borel 可测的原像平均；在有限的临界值集上，则直接按各原像的重数求和。该平均保持非负性，且由有限和可知它与非负函数的单调极限相容。连续函数的积分恒等式已经证明，故由函数单调类定理（并对复函数取实、虚部）可将积分恒等式推广至所有有界 Borel 函数。于是对任意 Borel 集 $B\subset J$，

$$
\mu(A_j\cap p^{-1}(B))=\frac1d\mu(B),\qquad 1\le j\le d.
$$

临界值集在右侧不贡献质量。反复应用该式，对任意 $i_0,\ldots,i_{n-1}\in\{1,\ldots,d\}$，

$$
\mu(A_{i_0}\cap p^{-1}(A_{i_1})\cap\cdots\cap p^{-(n-1)}(A_{i_{n-1}}))=d^{-n}.
$$

因此，标签所确定的长度 $n$ 轨迹词在 $d^n$ 种可能中均匀分布，其熵恰为 $n\log d$。此处不要求标签唯一决定几乎所有初始点；建立熵的下界只需一个具有相应熵率的有限可测分割。

## 117.2 全纯轨迹图的局部面积下界

在 $\mathbb C^n$ 中考虑轨迹图

$$
\Gamma_n=\{\Phi_n(z)=(z,p(z),\ldots,p^{\circ(n-1)}(z)):z\in\mathbb C\}.
$$

这是光滑嵌入的全纯曲线，因为第一坐标为 $z$，且嵌入是固有的（proper，紧集原像紧）。其诱导欧氏面积元为 $\sum_{j=0}^{n-1}|(p^{\circ j})'(z)|^2dA(z)$。由全纯性可知，两条实参数切向量彼此正交，且具有相等的平方长度，即上述求和项。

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

曲面上的距离梯度为环境空间单位径向向量在切空间的正交投影，故其模不超过一。由余面积公式，最后的积分等于 $\mathcal A'(r)$（几乎处处）。具体而言，参数中的 $\rho^2$ 是非恒定实解析函数，其梯度的零点集具有二维面积零：至少一个偏导数不恒为零，其零点集面积为零。因此面积可由余面积积分表示，并在远离零的任意有限半径区间上绝对连续。于是 $\mathcal A'(r)\ge2\mathcal A(r)/r$ 几乎处处成立，$\mathcal A(r)/r^2$ 单调非减。中心是光滑嵌入点，局部小球面积之比趋于 $\pi$（在切平面图坐标中缩放，其导数趋于线性等距模型）。固有性保证不存在向中心聚集的远处参数分支。取小半径极限即得结论；所得二维面积常数与环境复维数 $n$ 无关。

## 117.3 拓扑熵上界

设 $J\subset\{|z|\le R\}$，由完全不变性，对 $z\in J$ 有 $|p^{\circ j}(z)|\le R$。长度 $n$ 的 Bowen 距离为

$$
d_n(z,w)=\max_{0\le j<n}|p^{\circ j}(z)-p^{\circ j}(w)|.
$$

令 $s_n(\varepsilon)$ 为 $J$ 中两两 Bowen 距离不小于 $\varepsilon>0$ 的点集的最大基数，由紧性知该量有限。相应轨迹图上各点的欧氏距离也不小于 $\varepsilon$，故以这些点为中心、半径 $\varepsilon/3$ 的球两两不交。每个球中的曲线面积至少为 $\pi(\varepsilon/3)^2$。在各球内，曲线上任一点的每个复坐标模均不超过 $R+\varepsilon/3=:R'$。因此这些球中的曲线总面积不超过参数区域

$$
D_n=\{z:|p^{\circ j}(z)|\le R'\ \text{对所有 }0\le j<n\}
$$

上的面积约束。由全纯映射面积换元式（计原像重数），

$$
\int_{D_n}\sum_{j=0}^{n-1}|(p^{\circ j})'(z)|^2dA(z)
\le\pi(R')^2\sum_{j=0}^{n-1}d^j
=\pi(R')^2\frac{d^n-1}{d-1}.
$$

对每个 $j$，面积换元公式中 $p^{\circ j}$ 的原像重数之和不超过 $d^j$（恒等映射对应 $j=0$）。临界值集合有限，不影响二维面积积分。综合上述估计，

$$
s_n(\varepsilon)\le
\frac{9(R+\varepsilon/3)^2}{\varepsilon^2(d-1)}d^n.
$$

以分离集定义拓扑熵 $h_{\rm top}(p|_J)=\lim_{\varepsilon\downarrow0}\limsup_{n\to\infty}n^{-1}\log s_n(\varepsilon)$，得到 $h_{\rm top}(p|_J)\le\log d$。

## 117.4 测度熵与拓扑熵的等式

对任意有限 Borel 分割 $\mathcal P=(P_1,\ldots,P_m)$，令 $H(\mathcal P)=-\sum_i\mu(P_i)\log\mu(P_i)$，约定 $0\log0=0$。分割熵率为

$$
h_\mu(p,\mathcal P)=\lim_{n\to\infty}\frac1n H\left(\bigvee_{j=0}^{n-1}p^{-j}\mathcal P\right).
$$

由不变性、熵的次可加性及 Fekete 引理知该极限存在。测度熵定义为全部有限分割熵率的上确界。117.1 的标签分割给出 $h_\mu(p)\ge\log d$。

以下直接建立上界，不引用变分原理。任取分割 $\mathcal P$，选取两两不交的紧集 $K_i\subset P_i$，使余集 $K_0=J\setminus\bigcup_iK_i$ 的质量 $\delta$ 任意小。定义 $\mathcal Q=(K_0,K_1,\ldots,K_m)$。由于在 $K_i$（$i\ge1$）上 $\mathcal P$ 的标签已确定，条件熵满足 $H(\mathcal P\mid\mathcal Q)\le\delta\log m$。由熵的链式法则及不变性，

$$
h_\mu(p,\mathcal P)\le h_\mu(p,\mathcal Q)+\delta\log m.
$$

在非空的正标签紧集 $K_i$（$i\ge1$）中，选 $\varepsilon>0$ 小于任意两个不同此类紧集间距离的一半（若至多一个非空正标签紧集，任取正值）。长度 $n$ 的最大 $\varepsilon$ 分离集同时提供开 Bowen 球覆盖：否则可加入未覆盖点。将每个点赋给第一个覆盖它的中心，以该中心编号和其 $\mathcal Q$ 轨迹的零标签位置掩码编码点的 $\mathcal Q$ 轨迹词。确切地说，两个点具有相同中心和相同零标签位置掩码时，由 Bowen 距离的三角不等式知 $d_n(z,w)<2\varepsilon$。特别地，在任一非零标签位置 $j$，有 $|p^{\circ j}(z)-p^{\circ j}(w)|<2\varepsilon$，故相应迭代点不可能落于不同的非空正标签紧集 $K_i$。故它们的词相同。中心编号的熵至多 $\log s_n(\varepsilon)$；而每个零标签二元掩码位由不变性具有概率 $\delta$，其联合熵至多 $nH_2(\delta)$，其中 $H_2(\delta)=-\delta\log\delta-(1-\delta)\log(1-\delta)$。所以

$$
h_\mu(p,\mathcal Q)\le\log d+H_2(\delta).
$$

令 $\delta\downarrow0$，得到任意分割的熵率不超过 $\log d$，最终

$$
\boxed{h_\mu(p)=\log d=h_{\rm top}(p|_J).}
$$

为验证最后一个等号所需的拓扑熵下界，保留编码估计中的分离集基数，不使用其几何上界。除以 $n$ 取上极限，即得
$$
h_\mu(p,\mathcal P)\le\limsup_{n\to\infty}\frac{\log s_n(\varepsilon)}{n}+H_2(\delta)+\delta\log m
\le h_{\rm top}(p|_J)+H_2(\delta)+\delta\log m.
$$
令 $\delta\downarrow0$（各次所选 $\varepsilon$ 可依赖于紧集），再对有限分割取上确界，得到 $h_\mu(p)\le h_{\rm top}(p|_J)$。结合已证的上下界即完成证明，无须引用变分原理。本章不证明最大熵概率测度的唯一性。

## 117.5 习题

<div data-mb-exercise="ch117-ex01">

利用逆分支标签的平衡性恒等式严格归纳长度 $n$ 的词概率为 $d^{-n}$，并计算其 Shannon 熵。

</div>

<div data-mb-exercise="ch117-ex02">

对全纯轨迹图 $\Phi_n$ 逐项计算诱导度量、面积元及 $\Delta_{\Gamma_n}|Z-Z_0|^2=4$。

</div>

<div data-mb-exercise="ch117-ex03">

当 $p(z)=z^d$ 时，直接计算轨迹图对应参数圆盘 $|z|\le1$ 的面积，验证面积上界中的次数求和式。

</div>

<div data-mb-exercise="ch117-ex04">

证明最大 $\varepsilon$ 分离集给出半径 $\varepsilon$（开球）的覆盖，并证明中心编号和零掩码共同决定分割 $\mathcal Q$ 的轨迹词。

</div>

<div data-mb-exercise="ch117-ex05">

利用有限分割的条件熵证明 $h_\mu(p,\mathcal P)\le h_\mu(p,\mathcal Q)+\delta\log m$。再由面积估计建立测度熵的上界，并说明为何无需证明逆分支标签分割为生成分割。

</div>

[本章习题解答](SOLUTIONS.md#第一百一十七章)
