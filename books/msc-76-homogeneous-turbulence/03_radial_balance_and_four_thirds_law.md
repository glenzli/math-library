# 第三章　四分之三律在什么尺度下出现

把两支探针的间距固定，再让它们指向不同方向。若统计量随旋转保持一致，探针在每个方向读到相同的径向通量。此时可以把上一章的两点等式对分离向量的一整个球积分。球面积和体积的比例给出一个简单系数，黏性与外力的两项余量则决定这一系数何时能从数据中直接读到。

## 3.1 把分离向量上的通量积到球面

在[第二章](02_karman_howarth_monin_identity.md)的光滑性和空间均匀性假设外，设速度与体力的联合统计具有各向同性，且 $D$ 不随时间变化。固定一个时刻，省略时间参数，以 $\ell=|r|$ 记分离距离。按第一章，$B(r)=B_L(\ell)\widehat r$，$D,G$ 是径向函数，遂记为 $D(\ell),G(\ell)$。$\varepsilon$ 对一个固定时刻也是常数。

**定理 3.1（有限尺度的径向平衡）。** 对任意 $\ell>0$，
$$
B_L(\ell)=-\frac43\varepsilon\ell+2\nu D'(\ell)
+\frac{2}{\ell^2}\int_0^\ell s^2G(s)\,\mathrm ds .
$$

**证明。** 对 $\partial_t D=0$ 时的两点等式在分离向量的球 $|r|\le\ell$ 积分。通量散度积分为 $4\pi\ell^2B_L(\ell)$，由散度定理，黏性项积分为 $2\nu 4\pi\ell^2D'(\ell)$。耗散常数项的积分为 $-4\varepsilon(4\pi\ell^3/3)$。外力项使用径向体积元给出 $8\pi\int_0^\ell s^2G(s)\,\mathrm ds$。除以 $4\pi\ell^2$ 即得等式。光滑性保证可以在整个球上积分，无需额外的原点通量。$\square$

**推论 3.2（四分之三律的余项界）。** 有
$$
\left|B_L(\ell)+\frac43\varepsilon\ell\right|
\le 2\nu |D'(\ell)|+\frac{2\ell}{3}\sup_{0\le s\le\ell}|G(s)|.
$$
沿一列符合定理 3.1 的模型及尺度，设 $\varepsilon>0$，并且
$$
\frac{\nu |D'(\ell)|}{\varepsilon\ell}\longrightarrow0,\qquad
\frac{\sup_{0\le s\le\ell}|G(s)|}{\varepsilon}\longrightarrow0 .
$$
则 $B_L(\ell)/(\varepsilon\ell)\to-4/3$。

**证明。** 对定理 3.1 的两个余项取绝对值，外力项中用上确界控制，并积分 $\int_0^\ell s^2\,\mathrm ds=\ell^3/3$，得到第一个不等式。除以 $\varepsilon\ell$，用两条极限条件即可。$\square$

这条定律的左侧是 $\langle(\delta_r u\cdot\widehat r)|\delta_r u|^2\rangle$，包含了纵向和横向速度差。纵向增量单独立方是另一个统计量。讨论尺度时，两个余项条件必须分别检查。在固定黏度的光滑场里，若 $\sup|\nabla u|^3$ 在某个局部邻域有可积上界，则沿线积分给出 $|B_L(\ell)|=O(\ell^3)$。这解释了为什么仅令 $\ell$ 趋于零时，不能从一个正的固定耗散得到线性的三阶通量。

## 3.2 一个平稳场里三项恰好抵消

重新取第一章的各向同性随机平面波，保留常幅度 $A$，再令 $b=\nu k^2u$、压力为常数。因为每个样本都有 $(u\cdot\nabla)u=0$ 与 $\Delta u=-k^2u$，体力正好补偿黏性，所取样本场平稳。由相位对称性和直接计算，
$$
B_L(\ell)=0,\qquad
\varepsilon=\frac{\nu k^2A^2}{2},\qquad
G(\ell)=\nu k^2D(\ell),\qquad
D(\ell)=A^2[1-\operatorname{sinc}(k\ell)] .
$$
正耗散在这个例子里一直存在，但三阶通量恒为零。可以独立核对整个方程。每个方向的 $\cos(k n\cdot r)$ 都满足 $\Delta_r\cos(k n\cdot r)=-k^2\cos(k n\cdot r)$，对方向取平均得 $\Delta_r D=A^2k^2\operatorname{sinc}(k\ell)$。因此
$$
2\nu\Delta_r D-4\varepsilon+2G
=2\nu k^2 A^2\big[\operatorname{sinc}(k\ell)-1+1-\operatorname{sinc}(k\ell)\big]=0 .
$$
这是一个可以手算的有外力统计场，说明正耗散只给出平衡中的一个项。要把通量读成线性律，黏性与外力余项都需要相对于耗散的尺度项足够小。

## 习题

<div data-mb-exercise="ch03-ex01">

**练习 3.1。** 假设在 $0\le s\le\ell$ 有 $G(s)=g_2s^2$，其中 $g_2$ 是常数。求定理 3.1 中外力项的精确值，并说明它随 $\ell$ 变化的幂次。

</div>

<div data-mb-exercise="ch03-ex02">

**练习 3.2。** 在一组无量纲数据中取 $\varepsilon=3$、$\ell=2$、$\nu=1/4$、$D'(\ell)=1$ 且 $\sup|G|\le3/10$。用推论 3.2 给出 $B_L(\ell)$ 的保证区间。

</div>

<div data-mb-exercise="ch03-ex03">

**练习 3.3。** 对 3.2 节的平稳平面波，求 $\lim_{\ell\downarrow0}2\nu D'(\ell)/\ell$。核对它与 $4\varepsilon/3$ 的关系，并估计外力项除以 $\ell$ 后的阶。

</div>

<div data-mb-exercise="ch03-ex04">

**练习 3.4。** 假设在 $|r|=s\le\ell$ 时，$\langle|\delta_r u|^2\rangle^{1/2}\le M s^h$ 且 $\langle|\delta_r b|^2\rangle^{1/2}\le Ls$，其中 $h\ge0$。用 Cauchy–Schwarz 不等式给出定理 3.1 中外力项的上界。

</div>

<div data-mb-exercise="ch03-ex05">

**练习 3.5。** 只假设光滑、空间均匀且 $\partial_t D=0$，允许各向异性。将 $B(\ell\omega)\cdot\omega$、$D(\ell\omega)$ 和 $G(\ell\omega)$ 分别对单位球面的方向 $\omega$ 取归一化面积平均，记为 $\overline B_L(\ell),\overline D(\ell),\overline G(\ell)$。证明定理 3.1 的球积分公式仍成立，只需把三个量换成这些方向平均。

</div>

[本章习题解答](SOLUTIONS.md#第三章)
